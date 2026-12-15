import FromAxioms.TwoQubitGroup

/-!
# Exact generation from a Hermitian basis

This extends the inverse function argument of TwoQubitGroup to any finite
dimension. One prescribed direction has nonzero trace. Small determinant-one
products have zero coefficient in that direction by the local logarithm.
Only the other one-parameter groups must be available.
-/

namespace FromAxioms.GroupFromGenerators
open Matrix TwoQubitGroup Filter Topology
open Complex (I)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
local notation "Mat" => Matrix n n ℂ

def order (a : κ) : List κ := a :: (Finset.univ.erase a).toList

def product (P : κ → Mat) (a : κ) (z : κ → ℂ) : Mat :=
  ((order a).map fun i => NormedSpace.exp (z i • (I • P i))).prod

variable (P : κ → Matrix n n ℂ) (a : κ)
  (hp : ∀ i, (P i).IsHermitian)

theorem product_zero : product P a 0 = 1 := by
  simp [product, NormedSpace.exp_zero]

include hp in
theorem product_star (z : κ → ℂ) : product P a (star z) * (product P a z)ᴴ = 1 := by
  unfold product
  rw [conjTranspose_list_prod, List.map_map]
  refine list_prod_mul_reverse_prod (order a) _ _ fun i => ?_
  have hB : (z i • (I • P i))ᴴ = -(star z i • (I • P i)) := by
    rw [conjTranspose_smul, conjTranspose_smul, (hp i).eq,
      show (star I : ℂ) = -I from Complex.conj_I, neg_smul, smul_neg]
    rfl
  simp only [Function.comp_apply]
  rw [← Matrix.exp_conjTranspose, hB,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (star z i • (I • P i))).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

variable {H : Submonoid (Matrix n n ℂ)}
  (ht : (P a).trace ≠ 0) (hz : ∀ i, i ≠ a → (P i).trace = 0)
  (hspan : ∀ X : Matrix n n ℂ, ∃ c : κ → ℂ, X = ∑ i, c i • P i)
  (hdim : Fintype.card κ = Fintype.card n * Fintype.card n)
  (hm : ∀ i, i ≠ a → ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • (I • P i)) ∈ H)

include hp ht hz hspan hdim hm in
theorem near_one :
    ∃ N ∈ 𝓝 (1 : Mat), ∀ U ∈ N, Uᴴ * U = 1 → U.det = 1 → U ∈ H := by
  classical
  let lin : κ → ((κ → ℂ) →L[ℂ] Mat) :=
    fun i => (ContinuousLinearMap.proj i).smulRight (I • P i)
  have hlin : ∀ i z, lin i z = z i • (I • P i) := fun i z => rfl
  have hderiv : HasStrictFDerivAt (product P a) ((order a).map lin).sum 0 := by
    have h := hasStrictFDerivAt_list_prod_exp ((order a).map lin)
    have hfun : (fun x => (((order a).map lin).map fun ℓ => NormedSpace.exp (ℓ x)).prod) =
        (product P a) := by
      funext z
      simp only [List.map_map, Function.comp_def, hlin, product]
    rwa [hfun] at h
  set D := ((order a).map lin).sum with hD
  have hDapply : ∀ z, D z = ∑ i, z i • (I • P i) := by
    intro z
    rw [hD, order, List.map_cons, List.sum_cons, Finset.sum_map_toList,
      _root_.add_apply, _root_.sum_apply]
    simp only [hlin]
    exact Finset.add_sum_erase _ (fun i => z i • (I • P i)) (Finset.mem_univ _)
  have hsurj : Function.Surjective D := by
    intro X
    obtain ⟨c, hc⟩ := hspan X
    refine ⟨fun i => -I * c i, ?_⟩
    rw [hDapply, hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    linear_combination (-c i) * Complex.I_mul_I
  have hrank : Module.finrank ℂ (κ → ℂ) = Module.finrank ℂ Mat := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_matrix, Module.finrank_self]
    simp [hdim]
  have hinj : Function.Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := (D : (κ → ℂ) →ₗ[ℂ] Mat))).mpr hsurj
  let De : (κ → ℂ) ≃L[ℂ] Mat :=
    (LinearEquiv.ofBijective (D : (κ → ℂ) →ₗ[ℂ] Mat)
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hΦ : HasStrictFDerivAt (product P a) (De : (κ → ℂ) →L[ℂ] Mat) 0 :=
    hderiv.congr_fderiv (ContinuousLinearMap.ext fun z => rfl)
  let e := hΦ.toOpenPartialHomeomorph (product P a)
  have he : ∀ z, e z = (product P a) z := fun z => rfl
  have h0src : (0 : κ → ℂ) ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source
  let val := fun z : κ → ℂ => (z a * I * (P a).trace).im
  let s : Set (κ → ℂ) :=
    e.source ∩ (star ⁻¹' e.source) ∩ {z | |val z| < Real.pi}
  have hs_open : IsOpen s :=
    (e.open_source.inter (e.open_source.preimage continuous_star)).inter
      (isOpen_lt (show Continuous (fun z => |val z|) by unfold val; fun_prop) continuous_const)
  have hs0 : (0 : κ → ℂ) ∈ s :=
    ⟨⟨h0src, by simpa using h0src⟩, by simp [val, Real.pi_pos]⟩
  refine ⟨e '' s, ?_, ?_⟩
  · have h := e.image_mem_nhds h0src (hs_open.mem_nhds hs0)
    rwa [he, product_zero] at h
  · rintro U ⟨z, ⟨⟨hze, hsz⟩, hsmall⟩, rfl⟩ hU hdet
    rw [he] at hU hdet ⊢
    have hstar : product P a (star z) = product P a z := by
      calc
        _ = product P a (star z) * ((product P a z)ᴴ * product P a z) := by rw [hU, mul_one]
        _ = _ := by rw [← mul_assoc, product_star P a hp, one_mul]
    have hzz : star z = z := e.injOn hsz hze (by rw [he, he]; exact hstar)
    have hreal (i) : z i = ((z i).re : ℂ) := by
      have h1 : (starRingEnd ℂ) (z i) = z i := congrFun hzz i
      exact (Complex.conj_eq_iff_re.mp h1).symm
    let R := ((Finset.univ.erase a).toList.map
      fun i => NormedSpace.exp (z i • (I • P i))).prod
    have hsplit : product P a z = NormedSpace.exp (z a • (I • P a)) * R := rfl
    let K : Submonoid Mat :=
      { carrier := {U | U ∈ H ∧ U.det = 1}
        one_mem' := ⟨H.one_mem, det_one⟩
        mul_mem' := fun {U V} h k => ⟨H.mul_mem h.1 k.1,
          by rw [det_mul, h.2, k.2, one_mul]⟩ }
    have hr : R ∈ K := by
      refine list_prod_mem fun M hM => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
      have hi' := Finset.ne_of_mem_erase (Finset.mem_toList.mp hi)
      exact ⟨by rw [hreal i]; exact hm i hi' _,
        by rw [smul_smul, det_exp_smul_hermitian (hp i), hz i hi', mul_zero, Complex.exp_zero]⟩
    have hr' : R ∈ H ∧ R.det = 1 := hr
    rw [hsplit, det_mul, hr'.2, mul_one, smul_smul, det_exp_smul_hermitian (hp a)] at hdet
    have hs : |val z| < Real.pi := hsmall
    have heq := Complex.log_exp (x := z a * I * (P a).trace)
      (abs_lt.mp hs).1 (abs_lt.mp hs).2.le
    rw [hdet, Complex.log_one] at heq
    have hza := (mul_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_right ht)).resolve_right
      Complex.I_ne_zero
    rw [hsplit, hza, zero_smul, NormedSpace.exp_zero, one_mul]
    exact hr'.1

theorem tendsto_small (X : Mat) :
    Tendsto (fun m : ℕ => NormedSpace.exp (((m : ℂ)⁻¹) • X)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ => ((m : ℂ)⁻¹) • X) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const X
    simpa using this
  have h2 : ContinuousAt (NormedSpace.exp : Mat → Mat) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℂ)).hasFDerivAt.continuousAt
  have h3 := h2.tendsto.comp h1
  rwa [NormedSpace.exp_zero] at h3

include hp ht hz hspan hdim hm in
theorem specialUnitary_subset (U : Mat) (hU : Uᴴ * U = 1) (hdet : U.det = 1) : U ∈ H := by
  obtain ⟨X, hX, htr, rfl⟩ := exists_log_of_special_unitary hU hdet
  obtain ⟨N, hN, hNr⟩ := near_one P a hp ht hz hspan hdim hm
  obtain ⟨m, hmN, hm⟩ :=
    (((tendsto_small X).eventually_mem hN).and (eventually_gt_atTop 0)).exists
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hY : ((m : ℂ)⁻¹ • X)ᴴ = -((m : ℂ)⁻¹ • X) := by
    rw [conjTranspose_smul, hX, smul_neg]
    congr 2
    simp
  have hYtr : ((m : ℂ)⁻¹ • X).trace = 0 := by rw [trace_smul, htr, smul_zero]
  obtain ⟨h1, h2⟩ := exp_special_unitary hY hYtr
  have hpow : NormedSpace.exp X = (NormedSpace.exp ((m : ℂ)⁻¹ • X)) ^ m := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hm',
      one_smul]
  rw [hpow]
  exact pow_mem (hNr _ hmN h1 h2) m

/-- Remove the global phase in any nonempty finite dimension. -/
theorem phase [Nonempty n] {U : Mat} (hU : Uᴴ * U = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ V : Mat, (Vᴴ * V = 1 ∧ V.det = 1) ∧ U = c • V := by
  let d := Fintype.card n
  have hd : d ≠ 0 := Fintype.card_ne_zero
  have hdet : star U.det * U.det = 1 := by
    rw [← det_conjTranspose, ← det_mul, hU, det_one]
  have hnorm : ‖U.det‖ = 1 := by
    rw [Complex.star_def, Complex.conj_mul'] at hdet
    have h2 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast hdet
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have hd0 : U.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let c := Complex.exp (Complex.log U.det / d)
  have hc : c ^ d = U.det := by
    unfold c
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hd : (d : ℂ) ≠ 0),
      Complex.exp_log hd0]
  have hcnorm : ‖c‖ = 1 := by
    have h : ‖c‖ ^ d = 1 := by rw [← norm_pow, hc, hnorm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd).mp h
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  refine ⟨c, hcnorm, c⁻¹ • U, ⟨?_, ?_⟩, ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul, Complex.star_def,
      Complex.conj_mul', norm_inv, hcnorm, inv_one]
    simp
  · rw [det_smul, inv_pow, hc, inv_mul_cancel₀ hd0]
  · rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]

end
end FromAxioms.GroupFromGenerators
