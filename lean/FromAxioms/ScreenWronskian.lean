import FromAxioms.HorizonCuts

/-!
# Wronskians of transverse geodesic deviations

The first solution is the differential of the normal exponential map.
The second varies only the initial velocity. Symmetry of the tidal
curvature conserves their matrix Wronskian, even at singular times.
-/
namespace FromAxioms.HorizonCuts
open Matrix Raychaudhuri Set
open scoped Matrix.Norms.Operator
noncomputable section

theorem transpose_deriv {A : ℝ → Screen} {B : Screen} {t : ℝ} (h : HasDerivAt A B t) :
    HasDerivAt (fun s => (A s)ᵀ) Bᵀ t := by
  rw [hasDerivAt_matrix_iff] at *
  exact fun i j => h j i

variable {J V K Y Z : ℝ → Screen} {s : ℝ}

theorem wronskian (hs : 0 ≤ s)
    (hj : ∀ t ∈ Icc 0 s, Deviation J V K t) (hy : ∀ t ∈ Icc 0 s, Deviation Y Z K t)
    (hk : ∀ t ∈ Icc 0 s, (K t).IsSymm) :
    (J s)ᵀ * Z s - (V s)ᵀ * Y s = (J 0)ᵀ * Z 0 - (V 0)ᵀ * Y 0 := by
  let W := fun t => (J t)ᵀ * Z t - (V t)ᵀ * Y t
  have D (t) (ht : t ∈ Icc 0 s) : HasDerivAt W 0 t := by
    have h := (Raychaudhuri.hasDerivAt_mul (transpose_deriv (hj t ht).velocity)
      (hy t ht).law).sub (Raychaudhuri.hasDerivAt_mul (transpose_deriv (hj t ht).law)
        (hy t ht).velocity)
    simp only [transpose_neg,transpose_mul,(hk t ht).eq,Matrix.mul_neg,Matrix.neg_mul,
      Matrix.mul_assoc,add_comm,sub_self] at h
    exact h
  exact constant_of_has_deriv_right_zero (f:=W) (fun t ht => (D t ht).continuousAt.continuousWithinAt)
    (fun t ht => (D t (Ico_subset_Icc_self ht)).hasDerivWithinAt) s (right_mem_Icc.mpr hs)

theorem twist_free (hs : 0 ≤ s)
    (hj : ∀ t ∈ Icc 0 s, Deviation J V K t) (hk : ∀ t ∈ Icc 0 s, (K t).IsSymm)
    (init : ((J 0)ᵀ * V 0).IsSymm) : (deformation J V s).IsSymm := by
  have h := wronskian hs hj hj hk
  have e := init.eq
  rw [transpose_mul,transpose_transpose] at e
  rw [e,sub_self,sub_eq_zero] at h
  by_cases hr : IsUnit (J s).det
  · have ht : IsUnit (J s)ᵀ.det := by rwa [det_transpose]
    have he := congrArg (fun A => ((J s)ᵀ)⁻¹ * A * (J s)⁻¹) h
    rw [nonsing_inv_mul_cancel_left _ _ ht,← Matrix.mul_assoc _ (V s)ᵀ (J s), mul_nonsing_inv_cancel_right _ _ hr] at he
    rw [Matrix.IsSymm,deformation,transpose_mul,transpose_nonsing_inv]
    exact he.symm
  simp [deformation,nonsing_inv_apply_not_isUnit _ hr,Matrix.IsSymm]

theorem phase_regular (hs : 0 ≤ s)
    (hj : ∀ t ∈ Icc 0 s, Deviation J V K t) (hy : ∀ t ∈ Icc 0 s, Deviation Y Z K t)
    (hk : ∀ t ∈ Icc 0 s, (K t).IsSymm) (hj0 : J 0 = 1) (hy0 : Y 0 = 0) (hz0 : Z 0 = 1)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) (he : J s *ᵥ w = 0) : V s *ᵥ w ≠ 0 := by
  have h := wronskian hs hy hj hk
  rw [hj0,hy0,hz0,transpose_zero,transpose_one,Matrix.zero_mul,Matrix.one_mul,zero_sub] at h
  intro hv
  have e := congrArg (fun A : Screen => A *ᵥ w) h
  simp only [sub_mulVec, ← mulVec_mulVec,he,hv,mulVec_zero,sub_zero,neg_mulVec,one_mulVec] at e
  exact hw (by simpa using e.symm)
end
end FromAxioms.HorizonCuts
