import math.SchwingerDefect

/-!
# Preserving a quantitative connected signal under localization

Keep the excess of the deficit above a fixed multiple of the product
of the four probe masses strictly positive. When a probe is split by
a smooth cutoff one of the two pieces must preserve this inequality.
-/
namespace Theory.SchwingerRefine
open Filter Topology MeasureTheory Metric Finset
open BulkDistribution (Plane Test)

open SchwingerGrowth (Points tensor)
open SchwingerDefect (deficit)
open scoped ContDiff
noncomputable section
variable {t : ℝ}

def Smaller (f g : Test) :=
  (∀ z, 0 ≤ g z) ∧ ∀ z, g z ≠ 0 → f z ≠ 0

theorem Smaller.trans {f g h : Test} (a : Smaller f g) (b : Smaller g h) :
    Smaller f h := ⟨b.1,fun z q => a.2 z (b.2 z q)⟩

theorem Smaller.support {f g : Test} (a : Smaller f g) :
    tsupport ⇑g ⊆ tsupport ⇑f := closure_mono fun z => a.2 z

theorem Smaller.compact {f g : Test} (a : Smaller f g) (h : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑g := h.isCompact.of_isClosed_subset (isClosed_tsupport _) a.support

theorem cut (f : Test) (x : Plane) {r : ℝ} (a : 0 < r) (c : HasCompactSupport ⇑f)
    (p : ∀ z, 0 ≤ f z) : ∃ g : Test, Smaller f g ∧ Smaller f (f-g) ∧
      (∀ z, g z ≠ 0 → dist z x < r) ∧ ∀ z, dist z x < r/2 → (f-g) z = 0 := by
  let u : ContDiffBump x.1 := ⟨r/2,r,half_pos a,half_lt_self a⟩
  let v : ContDiffBump x.2 := ⟨r/2,r,half_pos a,half_lt_self a⟩
  let b (z : Plane) := u z.1 * v z.2
  have d : ContDiff ℝ ∞ b := (u.contDiff.comp contDiff_fst).mul (v.contDiff.comp contDiff_snd)
  let g := (c.mul_right (f' := b)).toSchwartzMap ((f.smooth ⊤).mul d)
  have e (z : Plane) : g z = f z * b z := rfl
  have j (z : Plane) : 0 ≤ g z :=
    mul_nonneg (p z) (mul_nonneg u.nonneg v.nonneg)
  have l (z : Plane) : g z ≤ f z :=
    mul_le_of_le_one_right (p z) (mul_le_one₀ u.le_one v.nonneg v.le_one)
  refine ⟨g,⟨j,fun z h q => h (by rw [e,q,zero_mul])⟩,
    ⟨fun z => sub_nonneg.mpr (l z),fun z h q => h (by simp only [sub_apply,e,q,zero_mul,sub_zero])⟩,
    ?_,?_⟩
  · intro z h
    rw [Prod.dist_eq,max_lt_iff]
    have w := right_ne_zero_of_mul (show f z * (u z.1 * v z.2) ≠ 0 from h)
    exact ⟨lt_of_not_ge fun q => w (mul_eq_zero_of_left (u.zero_of_le_dist q) _),
      lt_of_not_ge fun q => w (mul_eq_zero_of_right _ (v.zero_of_le_dist q))⟩
  · intro z h
    rw [Prod.dist_eq,max_lt_iff] at h
    rw [sub_apply,e]
    unfold b
    rw [u.one_of_mem_closedBall (mem_closedBall.mpr h.1.le),
      v.one_of_mem_closedBall (mem_closedBall.mpr h.2.le),one_mul,mul_one,sub_self]

def Narrow (r : ℝ) (f : Test) := ∃ x : Plane, ∀ z, f z ≠ 0 → dist z x < r

theorem focus (Q : Test → ℝ) (u : ∀ g h, Q (g+h) = Q g + Q h)
    (f : Test) (c : HasCompactSupport ⇑f) (p : ∀ z, 0 ≤ f z) (j : 0 < Q f)
    {r : ℝ} (a : 0 < r) : ∃ g : Test, Smaller f g ∧ Narrow r g ∧ 0 < Q g := by
  have cover : tsupport ⇑f ⊆ ⋃ x : Plane, ball x (r/2) := fun z _ =>
    Set.mem_iUnion.mpr ⟨z,mem_ball_self (half_pos a)⟩
  obtain ⟨s,v⟩ := IsCompact.elim_finite_subcover c (fun x => ball x (r/2))
    (fun _ => isOpen_ball) cover
  have b (z) (h : f z ≠ 0) : ∃ x ∈ s, dist z x < r/2 := by
    obtain ⟨x,l⟩ := Set.mem_iUnion.mp (v (subset_tsupport _ h))
    obtain ⟨q,w⟩ := Set.mem_iUnion.mp l
    exact ⟨x,q,mem_ball.mp w⟩
  clear cover v
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have e : f = 0 := by
      ext z
      by_contra n
      obtain ⟨x,h,_⟩ := b z n
      exact notMem_empty x h
    subst f
    have l := u 0 0
    rw [zero_add] at l
    linarith
  | @insert x s _ ih =>
    obtain ⟨g,h,k,m,w⟩ := cut f x a c p
    by_cases q : 0 < Q g
    · exact ⟨g,h,⟨x,m⟩,q⟩
    have rpos : 0 < Q (f-g) := by
      have l := u (f-g) g
      rw [sub_add_cancel] at l
      linarith only [l,j,q]
    have rcover (z) (l : (f-g) z ≠ 0) : ∃ y ∈ s, dist z y < r/2 := by
      obtain ⟨y,t,d⟩ := b z (k.2 _ l)
      rcases mem_insert.mp t with e|e
      · subst y; exact (l (w z d)).elim
      exact ⟨y,e,d⟩
    obtain ⟨i,o,l,e⟩ := ih (f-g) (k.compact c) k.1 rpos rcover
    exact ⟨i,k.trans o,l,e⟩

def mass (g : Test) := ∫ x, g x

def total (f : Fin 4 → Test) := ∏ i, mass (f i)

theorem product_add (f : Fin 4 → Test) (i : Fin 4) (g h : Test)
    (A : Fin 4 → Test → ℝ) (a : A i (g+h) = A i g + A i h) :
    (∏ j, A j (Function.update f i (g+h) j)) =
      (∏ j, A j (Function.update f i g j)) + ∏ j, A j (Function.update f i h j) := by
  have e (w : Test) : (∏ j, A j (Function.update f i w j)) =
      A i w * ∏ j ∈ univ.erase i, A j (f j) := by
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [e,e,e,a,add_mul]

theorem mass_pos {g : Test} (k : HasCompactSupport ⇑g) (p : ∀ z, 0 ≤ g z)
    (w : ∃ z, g z ≠ 0) : 0 < mass g := by
  obtain ⟨z,h⟩ := w
  exact g.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero k p (x := z) h

def normalize (f : Fin 4 → Test) (i : Fin 4) : Test := (mass (f i))⁻¹ • f i

theorem normalized {f : Fin 4 → Test} {i : Fin 4} (p : 0 < mass (f i)) :
    (∫ z, normalize f i z) = 1 := by
  simp only [normalize,smul_apply,integral_const_mul,smul_eq_mul]
  exact inv_mul_cancel₀ p.ne'

theorem contained {f : Fin 4 → Test} {i : Fin 4} (u : ∀ z, 0 ≤ f i z) (p : 0 < mass (f i)) :
    Smaller (f i) (normalize f i) := by
  refine ⟨fun z => mul_nonneg (inv_pos.mpr p).le (u z),fun z h q => ?_⟩
  exact h (by simp [normalize,q])

end
end Theory.SchwingerRefine
