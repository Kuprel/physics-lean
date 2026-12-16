import FromAxioms.WeakTaylor
import FromAxioms.WeakPlane

/-!
# Taking the long-wavelength limit

Conservation at arbitrarily small nonzero momenta removes the constant
response. Inversion of all axes removes the odd orders. Dividing by
the squared momentum scale then gives a limit which inherits the frame
law and conservation of the full response.
-/
namespace FromAxioms.WeakField
noncomputable section
open Matrix Forces VariationalResponse
open Filter Topology

/-- Local regularity at zero, with the tensor and conservation laws
on the full symbol. No polynomial or leading operator is supplied. -/
structure Regular (K : Symbol) : Prop where
  smooth : ContDiffAt ℝ 4 K 0
  frames : Covariant K
  symm : Symmetric K
  ward : Transverse K

variable {K : Symbol}

theorem Covariant.even (hc : Covariant K) : Function.Even K := by
  have hl : Wigner.IsFrame (-1) := by simp [Wigner.IsFrame]
  intro k
  apply ContinuousLinearMap.ext
  intro h
  simpa only [push_neg, push_one, ContinuousLinearMap.id_apply, neg_mulVec, one_mulVec]
    using hc (-1) hl k h

theorem ray_zero (k : Vec) : Tendsto (fun t : ℝ => t • k) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using ht.smul (tendsto_const_nhds (x := k))

theorem divergence_scale (t : ℝ) (k : Vec) (h : Field) (j : Fin 4) :
    divergence (t • k) h j = t * divergence k h j := by
  simp only [divergence, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Regular.constant (H : Regular K) {h : Field} (hh : Sym h) : K 0 h = 0 := by
  have hz (k : Vec) (j : Fin 4) : divergence k (K 0 h) j = 0 := by
    have hc : Continuous (fun A : Op => divergence k (A h) j) := by
      unfold divergence
      fun_prop
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hc.tendsto _).comp (H.smooth.continuousAt.tendsto.comp (ray_zero k))) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hw := H.ward (t • k) h hh j
    rw [divergence_scale] at hw
    exact (mul_eq_zero.mp hw).resolve_left (ne_of_gt ht)
  funext i j
  have he := hz (Pi.single i 1) j
  simp [divergence, Pi.single_apply] at he
  exact he.resolve_left (Reciprocity.sgn_ne_zero i)

/-- Difference quotient as an operator, including on nonsymmetric
arguments where the constant term need not vanish. -/
def quotient (K : Symbol) (k : Vec) (t : ℝ) : Op :=
  (t^2)⁻¹ • (K (t • k) - K 0)

theorem Regular.limit (H : Regular K) (k : Vec) :
    Tendsto (quotient K k) (𝓝[>] 0) (𝓝 (second K k)) := by
  obtain ⟨R,hR,hc⟩ := control H.smooth
  let C := ‖iteratedFDeriv ℝ 4 K 0‖ + 1
  have hz : Tendsto (fun t : ℝ => C * t^2 * ‖k‖^4 / 6) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x := C)).mul (ht.pow 2)).mul
      (tendsto_const_nhds (x := ‖k‖^4))).div_const 6
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  have hs := (ray_zero k).norm.eventually_le_const (show ‖(0:Vec)‖ < R by simpa using hR)
  filter_upwards [hs, self_mem_nhdsWithin] with t ht hp
  have hp' : 0 < t := hp
  have he : quotient K k t - second K k =
      (t^2)⁻¹ • (K (t • k) - (K 0 + second K (t • k))) := by
    rw [second_scale, ← sub_sub, smul_sub, inv_smul_smul₀ (by positivity : t^2 ≠ 0), quotient]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (taylor_control hc H.frames.even ht) (by positivity)).trans_eq
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp']
  unfold C
  field_simp


theorem Regular.quadratic (H : Regular K) : Quadratic (second K) := by
  constructor
  · refine ⟨(1/2 : ℝ) • fderiv ℝ (fderiv ℝ K) 0, ?_⟩
    intro k
    rw [_root_.smul_apply, _root_.smul_apply, second]
  · intro L hl k h
    have ca : Continuous (fun A : Op => A (push L h)) := by fun_prop
    have cb : Continuous (fun A : Op => push L (A h)) := by fun_prop
    refine tendsto_nhds_unique_of_eventuallyEq ((ca.tendsto _).comp (H.limit _))
      ((cb.tendsto _).comp (H.limit k)) (Eventually.of_forall fun t => ?_)
    have he := H.frames L hl 0 h
    rw [mulVec_zero] at he
    simp only [Function.comp_apply, quotient, _root_.smul_apply, _root_.sub_apply, ← mulVec_smul,
      H.frames L hl, he, map_smul, map_sub]
  · intro k h hh i j
    have ct (r s : Fin 4) : Continuous (fun A : Op => A h r s) := by fun_prop
    refine tendsto_nhds_unique_of_eventuallyEq (((ct i j).tendsto _).comp (H.limit k))
      (((ct j i).tendsto _).comp (H.limit k)) (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply, quotient, _root_.smul_apply, _root_.sub_apply,
      H.constant hh, sub_zero, Pi.smul_apply, H.symm _ _ hh i j]
  · intro k h hh j
    have hc : Continuous (fun A : Op => divergence k (A h) j) := by
      unfold divergence
      fun_prop
    refine tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp (H.limit k))
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hw := H.ward (t • k) h hh j
    rw [divergence_scale] at hw
    have hz := (mul_eq_zero.mp hw).resolve_left (ne_of_gt ht)
    simp only [Function.comp_apply, quotient, _root_.smul_apply, _root_.sub_apply,
      H.constant hh, sub_zero]
    rw [← mul_zero (t^2)⁻¹, ← hz]
    simp only [divergence, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

end
end FromAxioms.WeakField
