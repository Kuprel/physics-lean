import checks.CheckSparseSites

/-!
# Translated products and their adjoints stay on the same clock

Integer translations and time reflection preserve the clock. For
any finite train all large integer spacings also preserve the lower
bound on gaps, including the gaps between successive clusters.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology YangMills Wilson Wilson.ObservablePhases
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g} {δ : ℕ → ℝ} {S : Set Space} {k : ℕ}
  {M : Maxwell.Reference g} (D : WilsonData M C) {w : ObservablePhases.Word C}

theorem clock_neg {x : ℝ} (h : clock δ x) : clock δ (-x) := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨-i,j,?_⟩
  rw [Int.cast_neg]
  rcases h with h|h
  · right; linarith
  left; linarith

theorem clock_add {x : ℝ} (h : clock δ x) (m n : ℕ) : clock δ (x + m * (n : ℝ)) := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨i + m * (n : ℤ),j,?_⟩
  push_cast
  rcases h with h|h
  · left; linarith
  right; linarith

def mirror (x : Spacetime) : Spacetime :=
  WithLp.toLp 2 fun i => if i = timeAxis then -x i else x i

theorem mirror_time (x : Spacetime) : time (mirror x) = -time x := by simp [mirror,time]

theorem mirror_space (x : Spacetime) : spatial (mirror x) = spatial x := by
  ext i
  change (if i.castSucc = Fin.last 3 then -x i.castSucc else x i.castSucc) = _
  rw [ite_eq_right (Fin.castSucc_ne_last i)]
  rfl

theorem reflect (h : allowed δ S w) : allowed δ S (reflected D w) := by
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h₀ := h.1 q (List.mem_reverse.mp hq)
    change admitted δ S (mirror q.1)
    unfold admitted
    rw [mirror_time,mirror_space]
    exact ⟨clock_neg h₀.1,h₀.2⟩
  rw [reflected,List.pairwise_map,List.pairwise_map,List.pairwise_reverse]
  apply (List.pairwise_map.mp h.2).imp
  intro x y hxy
  change spaced (mirror y.1) (mirror x.1)
  unfold spaced at *
  rw [mirror_time,mirror_time]
  linarith

def moved (m n : ℕ) (w : ObservablePhases.Word C) : ObservablePhases.Word C :=
  w.map fun p => (p.1 + WilsonTime.along (m * (n : ℝ)),p.2)

theorem move (m n : ℕ) (h : allowed δ S w) : allowed δ S (moved m n w) := by
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h₀ := h.1 q hq
    change admitted δ S (q.1 + WilsonTime.along (m * (n : ℝ)))
    unfold admitted
    rw [(along_add _ _).1,(along_add _ _).2]
    exact ⟨clock_add h₀.1 m n,h₀.2⟩
  rw [moved,List.pairwise_map,List.pairwise_map]
  apply (List.pairwise_map.mp h.2).imp
  intro x y hxy
  change spaced (x.1 + WilsonTime.along (m * (n : ℝ)))
    (y.1 + WilsonTime.along (m * (n : ℝ)))
  unfold spaced at *
  rw [(along_add _ _).1,(along_add _ _).1]
  linarith

theorem far_apart (u : Fin k → ObservablePhases.Word C) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : Fin k, i < j →
      ∀ x ∈ moved i.val n (u i), ∀ y ∈ moved j.val n (u j), spaced x.1 y.1 := by
  have a : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin k, ∀ x ∈ (u i).toFinset, ∀ y ∈ (u j).toFinset,
      time x.1 + 1/3 - time y.1 ≤ n := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ => ?_
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [a] with n hn
  intro i j hij x hx y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  have h := hn i j p (List.mem_toFinset.mpr hp) q (List.mem_toFinset.mpr hq)
  have b : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  change spaced (p.1 + WilsonTime.along (i.val * (n : ℝ)))
    (q.1 + WilsonTime.along (j.val * (n : ℝ)))
  unfold spaced
  rw [(along_add _ _).1,(along_add _ _).1]
  linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) n)]

theorem trains (p : Fin k → Probe C δ S) (b : Fin k → Bool) :
    ∀ᶠ n in atTop, allowed δ S (train D (fun j => (p j).val) b n) := by
  let u := fun j => if b j then reflected D (p j).val.val else (p j).val.val
  have hu (i : Fin k) : allowed δ S (u i) := by
    unfold u
    split
    · exact reflect D (p i).property
    exact (p i).property
  filter_upwards [far_apart u] with n hn
  change allowed δ S (List.ofFn fun j => moved j.val n (u j)).flatten
  constructor
  · intro q h
    obtain ⟨l,hl,hq⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact (move i.val n (hu i)).1 q hq
  rw [List.pairwise_map,List.pairwise_flatten,List.pairwise_ofFn]
  refine ⟨?_,fun i j h => hn i j h⟩
  intro l hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact List.pairwise_map.mp (move i.val n (hu i)).2

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.clock_neg
#print axioms WilsonPublicCheck.Sparse.clock_add
#print axioms WilsonPublicCheck.Sparse.mirror
#print axioms WilsonPublicCheck.Sparse.mirror_time
#print axioms WilsonPublicCheck.Sparse.mirror_space
#print axioms WilsonPublicCheck.Sparse.reflect
#print axioms WilsonPublicCheck.Sparse.moved
#print axioms WilsonPublicCheck.Sparse.move
#print axioms WilsonPublicCheck.Sparse.far_apart
#print axioms WilsonPublicCheck.Sparse.trains
