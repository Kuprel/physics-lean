import Mathlib
import FromAxioms.Raychaudhuri
import FromAxioms.Curvature
import FromAxioms.Scales

import FromAxioms.Holography

-- Use the installed proofs for the earlier steps of this draft.
namespace FromAxioms.Holography.Draft

open Set MeasureTheory Filter Topology Real
open FromAxioms.Raychaudhuri

/-- twist of a symmetric matrix is zero -/
theorem twist_eq_zero_of_symm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsSymm) :
    twist B = 0 := by
  unfold twist
  rw [hB.eq, sub_self, smul_zero]

/-- The focusing inequality. -/
theorem focusing_inequality (J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (h : Deviation J J' K t) (hdet : (J t).det ≠ 0) (hsym : (deformation J J' t).IsSymm) :
    ∃ θ' : ℝ, HasDerivAt (expansion J J') θ' t ∧
      θ' ≤ -(expansion J J' t) ^ 2 / 2 - (K t).trace := by
  refine ⟨_, raychaudhuri_two J J' K t h hdet, ?_⟩
  rw [twist_eq_zero_of_symm _ hsym]
  have h1 := trace_sq_symm_nonneg (shear (deformation J J' t)) (shear_isSymm _)
  simp only [Matrix.mul_zero, Matrix.trace_zero, sub_zero]
  have h2 : -(expansion J J' t ^ 2 / 2) = -(expansion J J' t) ^ 2 / 2 := by ring
  linarith

theorem covariant_entropy_bound_for_bundle (J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (s s' : ℝ → ℝ) (l2 L : ℝ) (hl : 0 < l2) (hL : 0 ≤ L)
    (hdev : ∀ x ∈ Icc 0 L, Deviation J J' K x)
    (hdet : ∀ x ∈ Icc 0 L, 0 < (J x).det)
    (hsym : ∀ x ∈ Icc 0 L, (deformation J J' x).IsSymm)
    (hsc : ContinuousOn s (Icc 0 L)) (hsd : ∀ x ∈ Ioo 0 L, HasDerivAt s (s' x) x)
    (hgrad : ∀ x ∈ Ioo 0 L, s' x ≤ (K x).trace / (4 * l2))
    (h0 : s 0 ≤ -expansion J J' 0 / (4 * l2)) :
    ∫ x in 0..L, s x * (J x).det ≤ ((J 0).det - (J L).det) / (4 * l2) := by
  have hR : ∀ x ∈ Icc 0 L, HasDerivAt (expansion J J')
      (-(expansion J J' x ^ 2 / 2)
        - (shear (deformation J J' x) * shear (deformation J J' x)).trace
        - (twist (deformation J J' x) * twist (deformation J J' x)).trace - (K x).trace) x :=
    fun x hx => raychaudhuri_two J J' K x (hdev x hx) (hdet x hx).ne'
  have hA : ∀ x ∈ Icc 0 L,
      HasDerivAt (fun y => (J y).det) (expansion J J' x * (J x).det) x :=
    fun x hx => area_rate J J' x (hdev x hx).velocity (hdet x hx).ne'
  refine covariant_entropy_bound (expansion J J') _ s s' (fun x => (K x).trace)
    (fun x => (J x).det) l2 L hl hL
    (fun x hx => (hR x hx).continuousAt.continuousWithinAt)
    (fun x hx => hR x (Ioo_subset_Icc_self hx)) hsc hsd
    (fun x hx => (hA x hx).continuousAt.continuousWithinAt)
    (fun x hx => hA x (Ioo_subset_Icc_self hx))
    (fun x hx => (hdet x hx).le) ?_ hgrad h0
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  rw [twist_eq_zero_of_symm _ (hsym x hx')]
  have h1 := trace_sq_symm_nonneg (shear (deformation J J' x)) (shear_isSymm _)
  simp only [Matrix.mul_zero, Matrix.trace_zero, sub_zero]
  have h2 : -(expansion J J' x ^ 2 / 2) = -(expansion J J' x) ^ 2 / 2 := by ring
  linarith

end FromAxioms.Holography.Draft
