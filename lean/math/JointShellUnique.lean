import math.JointShellWindow

/-!
# Mixed mass moments and energy readings determine the joint law

The energy variable need only be tested at positive integer times.
An increasing union of bounded energy windows exhausts every rectangle.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {Q R : Measure (ℝ × ℝ)} {n : ℕ} {A B : Set ℝ} {t L : ℝ}

theorem from_windows (h : Supported Q) (g : Supported R) (e : ∀ n, energies Q n = energies R n) :
    Q = R := by
  let := h.finite
  apply Measure.ext_prod
  intro B A u a
  let f (i : ℕ) := B ×ˢ (A ∩ Iic ((i:ℝ)+1))
  have v : Monotone f := by
    intro i j b x z
    exact ⟨z.1,z.2.1,(mem_Iic.mp z.2.2).trans (by gcongr)⟩
  have w : (⋃ i, f i) = B ×ˢ A := by
    ext x
    constructor
    · intro k
      obtain ⟨i,r⟩ := mem_iUnion.mp k
      exact ⟨r.1,r.2.1⟩
    intro k
    obtain ⟨i,r⟩ := exists_nat_gt x.2
    exact mem_iUnion.mpr ⟨i,k.1,k.2,le_trans r.le (le_add_of_nonneg_right zero_le_one)⟩
  have eq (i : ℕ) : Q (f i) = R (f i) := by
    unfold f
    rw [← window_apply Q _ u,← window_apply R _ u,
      window_eq h g e (a.inter measurableSet_Iic) inter_subset_right (by positivity)]
  rw [← w,v.measure_iUnion,v.measure_iUnion]
  exact iSup_congr eq

theorem unique (h : Supported Q) (g : Supported R)
    (e : ∀ n j : ℕ, mixed Q n (j+1:ℝ) = mixed R n (j+1:ℝ)) : Q = R :=
  from_windows h g fun n => LaplaceTests.discrete_unique (h.represents n) (g.represents n) (e n)

end
end Theory.JointShell
