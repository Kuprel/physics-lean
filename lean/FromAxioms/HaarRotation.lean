import FromAxioms.HaarEntropy

/-!
# Transfer of infinitesimal rotations under Haar integration

Differentiating an invariant integral along two skew-adjoint directions
transfers a linear vector field acting on a holomorphic polynomial to
its adjoint acting on the conjugate polynomial.
-/
namespace FromAxioms.HaarRotation
open HaarEntropy MeasureTheory Filter NormedSpace
open scoped Topology
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
local notation "Op" => V →L[ℂ] V

structure Uniform (μ : Measure V) : Prop where
  sphere : ∀ᵐ z ∂μ, ‖z‖ = 1
  invariant : ∀ R : V ≃ₗᵢ[ℂ] V, μ.map R = μ

variable (u : Uniform μ)

include u in
theorem integrable {f : V → ℂ} (h : Continuous f) : Integrable f μ := by
  obtain ⟨C,b⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn h.continuousOn
  refine (integrable_const C).mono' h.aestronglyMeasurable ?_
  filter_upwards [u.sphere] with z hz
  exact b _ (by simpa [Metric.mem_sphere] using hz)

variable {P Q : V → ℂ}

def act (P : V → ℂ) (K : Op) (z : V) := fderiv ℂ P z (K z)

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
theorem cont (hp : ContDiff ℂ 1 P) (K : Op) : Continuous (act P K) :=
  (hp.continuous_fderiv one_ne_zero).clm_apply K.continuous

include u in
theorem infinitesimal (hp : ContDiff ℂ 1 P) (hq : ContDiff ℂ 1 Q)
    {K : Op} (hk : star K = -K) :
    (∫ z, act P K z * star (Q z) ∂μ) + (∫ z, P z * star (act Q K z) ∂μ) = 0 := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let +nondep : NormedAlgebra ℚ (Op) := .restrictScalars ℚ ℂ _
  let U := fun t : ℝ => exp (t • K)
  have du (t : ℝ) : HasDerivAt U (U t * K) t := hasDerivAt_exp_smul_const K t
  have cu : Continuous U := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have d (t : ℝ) (z : V) : HasDerivAt (fun r => U r z) (U t (K z)) t := by
    exact ((ContinuousLinearMap.apply ℂ V z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (du t)
  let F := fun t z => P (U t z) * star (Q (U t z))
  let G := fun t z => fderiv ℂ P (U t z) (U t (K z)) * star (Q (U t z)) +
    P (U t z) * star (fderiv ℂ Q (U t z) (U t (K z)))
  have df (t : ℝ) (z : V) : HasDerivAt (fun r => F r z) (G t z) t := by
    have a := (((hp.differentiable one_ne_zero) (U t z)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      t (d t z)
    have b := (((hq.differentiable one_ne_zero) (U t z)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      t (d t z)
    exact a.mul b.star
  have cp := hp.continuous
  have cq := hq.continuous
  have cf (t) : Continuous (F t) :=
    (cp.comp (U t).continuous).mul (cq.comp (U t).continuous).star
  have cg : Continuous (fun x : ℝ × V => G x.1 x.2) := by
    have a := hp.continuous_fderiv one_ne_zero
    have b := hq.continuous_fderiv one_ne_zero
    unfold G
    fun_prop
  obtain ⟨C,bd⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_sphere (0 : V) 1)).exists_bound_of_continuousOn cg.continuousOn
  have sz : Set.Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) one_pos
  have bound : ∀ᵐ z ∂μ, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖G t z‖ ≤ C := by
    filter_upwards [u.sphere] with z hz
    exact fun t ht => bd (t,z) ⟨ht,by simpa [Metric.mem_sphere] using hz⟩
  have d0 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) sz
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable) (integrable u (cf 0))
    (cg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    bound (integrable_const C) (ae_of_all _ fun z t _ => df t z)).2
  have inv (t) : (∫ z, F t z ∂μ) = ∫ z, P z * star (Q z) ∂μ := by
    have ku : U t ∈ unitary (Op) := exp_mem_unitary_of_mem_skewAdjoint
      (by rw [skewAdjoint.mem_iff]; simp [hk])
    let W : V ≃ₗᵢ[ℂ] V := Unitary.linearIsometryEquiv ⟨U t,ku⟩
    have p : MeasurePreserving W μ μ := ⟨W.continuous.measurable,u.invariant W⟩
    exact p.integral_comp W.toHomeomorph.measurableEmbedding
      (fun z => P z * star (Q z))
  have zero : HasDerivAt (fun t => ∫ z, F t z ∂μ) 0 0 := by
    rw [funext inv]
    exact hasDerivAt_const _ _
  have h := d0.unique zero
  rw [← integral_add (f := fun z => act P K z * star (Q z)) (g := fun z => P z * star (act Q K z))
    (integrable u ((cont hp K).mul cq.star))
    (integrable u (cp.mul (cont hq K).star))]
  simpa [G,U,act] using h

include u in
/-- Transfer an arbitrary complex linear direction by resolving it
into its two skew-adjoint parts. -/
theorem transfer (hp : ContDiff ℂ 1 P) (hq : ContDiff ℂ 1 Q) (K : Op) :
    (∫ z, act P K z * star (Q z) ∂μ) =
      ∫ z, P z * star (act Q (ContinuousLinearMap.adjoint K) z) ∂μ := by
  let L := fun (R : Op) (z : V) => act P R z * star (Q z)
  let R := fun (S : Op) (z : V) => P z * star (act Q S z)
  have il (S : Op) : Integrable (L S) μ := integrable u ((cont hp S).mul hq.continuous.star)
  have ir (S : Op) : Integrable (R S) μ := integrable u (hp.continuous.mul (cont hq S).star)
  let A := K - star K
  let B := Complex.I • (K + star K)
  have ha : star A = -A := by simp [A]
  have hb : star B = -B := by
    simp [B,star_smul,add_comm]
  have z (S) (h : star S = -S) : (∫ z, L S z + R S z ∂μ) = 0 := by
    rw [integral_add (il S) (ir S)]
    exact infinitesimal u hp hq h
  have e (x : V) :
      L A x + R A x - Complex.I * (L B x + R B x) =
        2 * (L K x - R (star K) x) := by
    simp only [L,R,A,B,act,sub_apply,add_apply,smul_apply,map_sub,map_smul,map_add,
      smul_eq_mul,Complex.star_def,map_mul,Complex.conj_I]
    linear_combination -((fderiv ℂ P x (K x) + fderiv ℂ P x (star K x)) * (starRingEnd ℂ) (Q x) -
      P x * ((starRingEnd ℂ) (fderiv ℂ Q x (K x)) + (starRingEnd ℂ) (fderiv ℂ Q x (star K x)))) * Complex.I_sq
  have ib : Integrable (fun x => L B x + R B x) μ := (il B).add (ir B)
  have ia : Integrable (fun x => L A x + R A x) μ := (il A).add (ir A)
  have eq := congrArg (fun f : V → ℂ => ∫ x, f x ∂μ) (funext e)
  rw [integral_sub ia (ib.const_mul _),integral_const_mul,z A ha,z B hb,integral_const_mul,
    integral_sub (il K) (ir (star K)),mul_zero,sub_zero] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (by norm_num))

open InnerProductSpace Module
open scoped InnerProductSpace

include u in
theorem contract (hp : ContDiff ℂ 1 P) (hq : ContDiff ℂ 1 Q) (v : V)
    {k : ℕ} (degree : ∀ z, fderiv ℂ P z z = k * P z) :
    ((finrank ℂ V : ℂ) + k) * (∫ z, (⟪v,z⟫_ℂ * P z) * star (Q z) ∂μ) =
      ∫ z, P z * star (fderiv ℂ Q z v) ∂μ := by
  let e := stdOrthonormalBasis ℂ V
  let J := Fin (finrank ℂ V)
  let A := fun i : J => rankOne ℂ (e i) v
  let F := fun i : J => fun z => (innerSL ℂ (e i)) z * P z
  have cf (i) : ContDiff ℂ 1 (F i) := ((innerSL ℂ (e i)).contDiff).mul hp
  let L := fun (i : J) z => act (F i) (A i) z * star (Q z)
  let R := fun (i : J) z => F i z * star (act Q (rankOne ℂ v (e i)) z)
  have move (i : J) : (∫ z, L i z ∂μ) = ∫ z, R i z ∂μ := by
    have h := transfer u (cf i) hq (A i)
    unfold A at h
    rw [adjoint_rankOne] at h
    exact h
  have left (z : V) : ∑ i, L i z =
      (finrank ℂ V + (k : ℂ)) * ((⟪v,z⟫_ℂ * P z) * star (Q z)) := by
    have a (i : J) : act (F i) (A i) z =
        ⟪v,z⟫_ℂ * fderiv ℂ P z (⟪e i,z⟫_ℂ • e i) + P z * ⟪v,z⟫_ℂ := by
      unfold act F A
      rw [fderiv_fun_mul (innerSL ℂ (e i)).differentiableAt (hp.differentiable one_ne_zero z),
        ContinuousLinearMap.fderiv,rankOne_apply]
      simp only [add_apply,smul_apply,map_smul,smul_eq_mul,innerSL_apply_apply]
      rw [inner_self_eq_norm_sq_to_K]
      simp only [e.orthonormal.1 i]
      simp
      ring
    simp only [L,← Finset.sum_mul,a,Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,
      Finset.sum_const,Finset.card_univ,J,Fintype.card_fin,nsmul_eq_mul]
    have h : ∑ i, ⟪e i,z⟫_ℂ • e i = z := by simpa only [e.repr_apply_apply] using e.sum_repr z
    rw [h,degree]
    ring
  have right (z : V) (hz : ‖z‖ = 1) : ∑ i, R i z = P z * star (fderiv ℂ Q z v) := by
    have a (i : J) : R i z =
        (⟪z,e i⟫_ℂ * ⟪e i,z⟫_ℂ) * (P z * star (fderiv ℂ Q z v)) := by
      simp only [R,F,act,rankOne_apply,innerSL_apply_apply,map_smul,smul_eq_mul,
        Complex.star_def,map_mul,inner_conj_symm]
      ring
    have s : ∑ i : J, ⟪z,e i⟫_ℂ * ⟪e i,z⟫_ℂ = ⟪z,z⟫_ℂ := e.sum_inner_mul_inner z z
    simp only [a,← Finset.sum_mul,s,inner_self_eq_norm_sq_to_K,hz]
    simp
  have li (i : J) : Integrable (L i) μ :=
    integrable u ((cont (cf i) (A i)).mul hq.continuous.star)
  have ri (i : J) : Integrable (R i) μ :=
    integrable u ((cf i).continuous.mul (cont hq _).star)
  rw [← integral_const_mul,show (fun z => _ * ((⟪v,z⟫_ℂ * P z) * star (Q z))) =
    (fun z => ∑ i, L i z) from funext fun z => (left z).symm]
  rw [integral_finsetSum _ (fun i _ => li i)]
  simp_rw [move]
  rw [← integral_finsetSum _ (fun i _ => ri i)]
  exact integral_congr_ae (u.sphere.mono right)

end
end FromAxioms.HaarRotation
