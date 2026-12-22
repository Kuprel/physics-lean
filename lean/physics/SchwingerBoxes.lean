import math.SchwingerBoxes
import physics.SchwingerSeparation

/-!
# Four individual probes with disjoint time supports

The negative connected distribution can be detected on a single product
of nonnegative compact smooth functions. Cover the compact witness by
products of bumps. Positivity of the lattice deficit lets a finite cover
detect the signal without a tensor density theorem on the open chamber.
-/
namespace Theory.SchwingerBoxes
open Filter Topology Finset
open BulkDistribution (Plane Test Φ)
open BulkState (state)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint tensor)
open SchwingerDefect (deficit connected two pairing cycle)
open scoped ContDiff
noncomputable section

variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)
include ht in
theorem majorize (n : ℕ) (F : Points 4 → ℝ) (s : Finset Box) (C : ℝ)
    (h : ∀ x, F x ≤ C * ∑ b ∈ s, b.eval x) :
    deficit t n F ≤ C * ∑ b ∈ s, deficit t n b.eval := by
  unfold deficit
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h _) (by positivity)) (SchwingerDefect.bound ht _ _ _ _).1)
  simp only [mul_sum,sum_mul]
  exact le_of_eq (sum_congr rfl fun b _ => by ring)
include ht hs in
theorem detect : ∃ b : Box, connected ht b.f < 0 := by
  obtain ⟨F,c,h,p⟩ := SchwingerSeparation.noncontact ht hs
  obtain ⟨s,C,u,e⟩ := dominate F c h
  have g := tendsto_finsetSum s fun b _ => SchwingerDefect.on_tensor ht hs b.f
  have a := le_of_tendsto_of_tendsto (SchwingerDefect.converges ht hs F)
    (g.const_mul C) (Eventually.of_forall fun n => majorize ht n F s C e)
  by_contra! bad
  exact (p.trans_le a).not_ge
    (mul_nonpos_of_nonneg_of_nonpos u (sum_nonpos fun b _ => neg_nonpos.mpr (bad b)))

theorem two_comm (a b : Test) : two ht a b = two ht b a :=
  congrArg (state ht) (mul_comm _ _)

theorem permute (f : Fin 4 → Test) (σ : Equiv.Perm (Fin 4)) :
    connected ht (f ∘ σ) = connected ht f := by
  have e (g : Fin 4 → Test) :
      connected ht g = state ht (∏ i, Φ ht (g i)) - sumPairs (two ht) g := rfl
  have a (g : Fin 4 → Test) : sumPairs (two ht) (g ∘ σ) = sumPairs (two ht) g := by
    induction σ using Equiv.Perm.swap_induction_on generalizing g with
    | one => rfl
    | swap_mul τ i j _ h => exact (h (g ∘ Equiv.swap i j)).trans (swap_pairs _ (two_comm ht) g i j)
  rw [e,e,a]
  exact congrArg (fun u => state ht u - sumPairs (two ht) f)
    (Equiv.prod_comp σ (fun i => Φ ht (f i)))

open BulkTransport (translate)

theorem translated (f : Fin 4 → Test) (z : Plane) :
    connected ht (fun i => translate z (f i)) = connected ht f := by
  have h (a b : Test) : two ht (translate z a) (translate z b) = two ht a b := by
    have e := BulkTransport.invariant ht univ ![a,b] z
    simpa only [two,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using e
  simp only [connected,pairing,h,BulkTransport.invariant]

include hs in
theorem separated : ∃ b : Split, connected ht b.f < 0 := by
  obtain ⟨a,p⟩ := detect ht hs
  let σ := Tuple.sort a.center
  have m : StrictMono (a.center ∘ σ) :=
    (Tuple.monotone_sort a.center).strictMono_of_injective (a.distinct.comp σ.injective)
  obtain ⟨d,left,right⟩ := exists_between (a.gap (σ 0) (σ 1) (m (by decide : (0:Fin 4) < 1)))
  let z : Plane := (-d,0)
  let f := fun i => BulkTransport.translate z (a.f (σ i))
  have q (i) : tsupport ⇑(f i) ⊆ {x : Plane | |x.1 + d - a.center (σ i)| ≤ a.rad} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) continuous_const)
    intro x u
    have v := a.near (σ i) (x-z) u
    change |x.1 - -d - a.center (σ i)| ≤ _ at v
    rw [sub_neg_eq_add] at v
    exact v
  have v (i) {x : Plane} (h : x ∈ tsupport ⇑(f i)) : |x.1 + d - a.center (σ i)| ≤ a.rad :=
    q i h
  have c (i) : HasCompactSupport ⇑(f i) :=
    (a.compact (σ i)).comp_homeomorph (Homeomorph.subRight z)
  have b : ∀ x ∈ tsupport ⇑(f 0), x.1 < 0 := by
    intro x hx
    linarith only [left,(abs_le.mp (v 0 hx)).2]
  have e : ∀ i : Fin 3, ∀ x ∈ tsupport ⇑(f i.succ), 0 < x.1 := by
    intro i x hx
    have w : a.center (σ 1) ≤ a.center (σ i.succ) := m.monotone (by fin_cases i <;> decide)
    linarith only [right,w,(abs_le.mp (v _ hx)).1]
  have g : ∀ i j, i < j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), x.1 < y.1 := by
    intro i j u x hx y hy
    linarith only [a.gap (σ i) (σ j) (m u),(abs_le.mp (v i hx)).2,(abs_le.mp (v j hy)).1]
  refine ⟨⟨f,c,fun i x => a.nonneg (σ i) (x-z),b,e,g⟩,?_⟩
  exact ((translated ht (a.f ∘ σ) z).trans (permute ht a.f σ)).trans_lt p

end
end Theory.SchwingerBoxes
