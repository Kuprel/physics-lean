import Mathlib
import math.Irreducible

/-!
# Separating nonnegative linear combinations from the open box
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

def combinations (K : ι → ι → ℝ) : Set (ι → ℝ) :=
  {v | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ j, v j = ∑ i, w i * K i j}

theorem closed_under_mixtures (K : ι → ι → ℝ) : Convex ℝ (combinations K) := by
  rintro f ⟨u,p,r⟩ g ⟨v,q,s⟩ a b ha hb _
  refine ⟨fun i => a*u i+b*v i,fun i => add_nonneg (mul_nonneg ha (p i))
    (mul_nonneg hb (q i)),fun j => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,r j,s j,mul_sum,add_mul,
    sum_add_distrib,mul_assoc]

theorem row (K : ι → ι → ℝ) (i : ι) {t : ℝ} (p : 0 ≤ t) : t • K i ∈ combinations K := by
  refine ⟨fun k => if i = k then t else 0,fun k => by dsimp only; split <;> positivity,fun j => ?_⟩
  simp [ite_mul]

theorem coeffs (f : StrongDual ℝ (ι → ℝ)) (v : ι → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  have e : (∑ i, v i • (Pi.single i 1 : ι → ℝ)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f v = f (∑ i, v i • (Pi.single i 1 : ι → ℝ)) := congrArg f e.symm
    _ = _ := by simp [mul_comm]

def box (ι : Type*) : Set (ι → ℝ) := Set.univ.pi (fun _ => Set.Ioo (1:ℝ) 2)

theorem separate_box [Nonempty ι] (K : ι → ι → ℝ) (d : Disjoint (box ι) (combinations K)) :
    ∃ y : ι → ℝ, 0 < ∑ j, y j ∧ (∀ i, ∑ j, y j*K i j ≤ 0) ∧
      ∀ z : ι → ℝ, (∀ j, 1 ≤ z j ∧ z j ≤ 2) → 0 ≤ ∑ j, y j*z j := by
  have m : Convex ℝ (box ι) := convex_pi fun _ _ => convex_Ioo _ _
  have h : IsOpen (box ι) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨f,c,u,v⟩ := geometric_hahn_banach_open m h (closed_under_mixtures K) d
  have a : c ≤ 0 := by
    have e := v 0 ⟨fun _ => 0, fun _ => le_rfl,fun _ => by simp⟩
    rwa [map_zero] at e
  have r (i : ι) : 0 ≤ f (K i) := by
    by_contra! o
    have k : 0 ≤ (c-1)/f (K i) :=
      div_nonneg_of_nonpos (by linarith only [a]) o.le
    have e := v _ (row K i k)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ o.ne] at e
    linarith only [e]
  let y := fun i => (-f) (Pi.single i 1)
  refine ⟨y,?_,fun i => ?_,fun z e => ?_⟩
  · have b : (fun _ : ι => (3:ℝ)/2) ∈ box ι := fun _ _ => by norm_num
    have g : 0 < (-f) (fun _ : ι => (3:ℝ)/2) := neg_pos.mpr ((u _ b).trans_le a)
    rw [coeffs,← sum_mul] at g
    exact pos_of_mul_pos_left g (by norm_num)
  · unfold y
    rw [← coeffs]
    exact neg_nonpos.mpr (r i)
  unfold y
  rw [← coeffs]
  have t : z ∈ closure (box ι) := by
    rw [box,closure_pi_set]
    intro j _
    rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
    exact e j
  exact closure_minimal (t:= {z | 0 ≤ (-f) z}) (fun w hw =>
    (neg_nonneg.mpr ((u w hw).le.trans a)))
    (isClosed_le continuous_const (-f).continuous) t

end
end Theory.MomentApproximation
