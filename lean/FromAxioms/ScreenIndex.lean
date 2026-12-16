import FromAxioms.ScreenWronskian

/-!
# The index form at a focal point

Take a Jacobi field vanishing at an interior point s. On the first
segment vary a constant field by an arbitrary multiple of the Jacobi
field. The endpoint at s stays fixed, so the second segment can stay
fixed too. Integration by parts makes the index affine in the multiple.
-/
namespace FromAxioms.HorizonCuts
open Matrix Raychaudhuri Set MeasureTheory
open scoped Matrix.Norms.Operator
noncomputable section
abbrev Transverse := Fin 2 → ℝ
variable {J V K : ℝ → Screen} {s : ℝ}

def integrand (A : Screen) (x v : Transverse) := v ⬝ᵥ v - (A *ᵥ x) ⬝ᵥ x

theorem flip {A : Screen} (h : A.IsSymm) (x y : Transverse) :
    (A *ᵥ x) ⬝ᵥ y = (A *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h.eq]

theorem vector_diff {A : ℝ → Screen} {B : Screen} (hd : HasDerivAt A B s) (w : Transverse) :
    HasDerivAt (fun t => A t *ᵥ w) (B *ᵥ w) s := by
  rw [hasDerivAt_pi]
  rw [hasDerivAt_matrix_iff] at hd
  intro i
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (hd i j).mul_const (w j)

theorem pair_diff {X Y : ℝ → Transverse} {x y : Transverse} (hx : HasDerivAt X x s)
    (hy : HasDerivAt Y y s) :
    HasDerivAt (fun t => X t ⬝ᵥ Y t) (x ⬝ᵥ Y s + X s ⬝ᵥ y) s := by
  rw [hasDerivAt_pi] at hx hy
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hx i).mul (hy i)

theorem green_deriv (hj : Deviation J V K s) (hk : (K s).IsSymm)
    (w v : Transverse) (b : ℝ) :
    HasDerivAt (fun t => (V t *ᵥ w) ⬝ᵥ (b^2 • (J t *ᵥ w) + (2*b) • v))
      (integrand (K s) (b • (J s *ᵥ w) + v) (b • (V s *ᵥ w)) + (K s *ᵥ v) ⬝ᵥ v) s := by
  have h := pair_diff (vector_diff hj.law w)
    (((vector_diff hj.velocity w).const_smul (b^2)).add_const ((2*b) • v))
  convert! h using 1
  simp only [integrand,Pi.smul_apply,neg_mulVec,← mulVec_mulVec,mulVec_add,mulVec_smul,
    dotProduct_add,add_dotProduct,smul_dotProduct,neg_dotProduct,dotProduct_smul,smul_eq_mul,
    flip hk v (J s *ᵥ w)]
  ring

set_option maxHeartbeats 650000 in
theorem green (hs : 0 ≤ s)
    (hj : ∀ t ∈ Icc 0 s, Deviation J V K t) (hk : ∀ t ∈ Icc 0 s, (K t).IsSymm)
    (hc : ∀ t ∈ Icc 0 s, ContinuousAt K t) (h0 : J 0 = 1) (hv : (V 0).IsSymm)
    (w v : Transverse) (he : J s *ᵥ w = 0) (b : ℝ) :
    (V 0 *ᵥ (b • w + v)) ⬝ᵥ (b • w + v) +
      (∫ t in (0:ℝ)..s, integrand (K t) (b • (J t *ᵥ w) + v) (b • (V t *ᵥ w))) =
      (V 0 *ᵥ v) ⬝ᵥ v - (∫ t in (0:ℝ)..s, (K t *ᵥ v) ⬝ᵥ v) +
      2*b*((V s *ᵥ w) ⬝ᵥ v) := by
  let f t := integrand (K t) (b • (J t *ᵥ w) + v) (b • (V t *ᵥ w))
  let g t := (K t *ᵥ v) ⬝ᵥ v
  have hf : IntervalIntegrable f volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    intro t ht
    have ha := (hj t ht).velocity.continuousAt
    have hb := (hj t ht).law.continuousAt
    have hd := hc t ht
    apply ContinuousAt.continuousWithinAt
    have cc : Continuous (fun p : Screen × Screen × Screen =>
        integrand p.1 (b • (p.2.1 *ᵥ w) + v) (b • (p.2.2 *ᵥ w))) := by
      have j : Continuous (fun p : Screen × Screen × Screen => b • (p.2.1 *ᵥ w) + v) :=
        (((continuous_fst.comp continuous_snd).matrix_mulVec continuous_const).const_smul b).add
          continuous_const
      have u : Continuous (fun p : Screen × Screen × Screen => b • (p.2.2 *ᵥ w)) :=
        ((continuous_snd.comp continuous_snd).matrix_mulVec continuous_const).const_smul b
      exact (u.dotProduct u).sub ((continuous_fst.matrix_mulVec j).dotProduct j)
    have hcomp := cc.continuousAt.comp (hd.prodMk (ha.prodMk hb))
    exact hcomp
  have hg : IntervalIntegrable g volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    intro t ht
    have hd := hc t ht
    apply ContinuousAt.continuousWithinAt
    have cc : Continuous (fun A : Screen => (A *ᵥ v) ⬝ᵥ v) :=
      (continuous_id.matrix_mulVec continuous_const).dotProduct continuous_const
    have hcomp := cc.continuousAt.comp hd
    exact hcomp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => (V t *ᵥ w) ⬝ᵥ (b^2 • (J t *ᵥ w) + (2*b) • v))
    (f':=fun t => f t + g t) (fun t ht =>
      green_deriv (hj t (uIcc_of_le hs ▸ ht)) (hk t (uIcc_of_le hs ▸ ht)) w v b) (hf.add hg)
  rw [intervalIntegral.integral_add hf hg,he,h0,one_mulVec,smul_zero,zero_add] at h
  change _ + (∫ t in (0:ℝ)..s, f t) = _ - (∫ t in (0:ℝ)..s, g t) + _
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,flip hv v w] at h ⊢
  linarith

end
end FromAxioms.HorizonCuts
