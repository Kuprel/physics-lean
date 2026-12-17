import FromAxioms.NullModeDensity

/-!
# A linear core with a sharp scalar field

The class contains all finite sums of smooth product profiles and is
dense in the full one-particle space. Its pointwise fields are obtained
from the very same probes as in the definition of stress.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

def packets : Submodule ℂ One :=
  Submodule.span ℂ (range fun p : Mode × Sheet => tensor p.1.ket (p.2.toLp 2 volume))

structure Core where
  line : Plane → Mode
  vector : One
  finite : vector ∈ packets
  realization : ⇑vector =ᵐ[volume] fun p => (line p.2).amplitude p.1
  sharp : ∀ ℏ z u a, Tendsto
    (fun n => ⟪probe Cut.origin ℏ z u a n,vector⟫_ℂ) atTop
    (𝓝 ((line (z.re,z.im)).potential ℏ u))

namespace Core

def simple (v : Mode) (g : Sheet) : Core where
  line p := v.times (g p)
  vector := tensor v.ket (g.toLp 2 volume)
  finite := Submodule.subset_span ⟨(v,g),rfl⟩
  realization := by
    filter_upwards [tensor_ae v.ket (g.toLp 2 volume),first_ae (Y:=Plane) v.ket_ae,
      second_ae (X:=ℝ) (g.coeFn_toLp 2 volume)] with p a b c
    rw [a,b,c,Mode.amplitude_times,mul_comm]
  sharp ℏ z u a := by
    simpa only [Cut.origin_T,Mode.potential_times,mul_comm (g _)]
      using probe_tensor Cut.origin v g ℏ z u a

def plus (v w : Core) : Core where
  line p := (v.line p).add (w.line p)
  vector := v.vector + w.vector
  finite := packets.add_mem v.finite w.finite
  realization := by
    filter_upwards [Lp.coeFn_add v.vector w.vector,v.realization,w.realization]
      with p a b c
    rw [a,Pi.add_apply,b,c,Mode.amplitude_add]
  sharp ℏ z u a := by
    simp only [inner_add_right,Mode.potential_add]
    exact (v.sharp ℏ z u a).add (w.sharp ℏ z u a)

def scale (c : ℂ) (v : Core) : Core where
  line p := (v.line p).times c
  vector := c • v.vector
  finite := packets.smul_mem c v.finite
  realization := by
    filter_upwards [Lp.coeFn_smul c v.vector,v.realization] with p a b
    rw [a,Pi.smul_apply,b,Mode.amplitude_times,smul_eq_mul]
  sharp ℏ z u a := by
    simp only [inner_smul_right,Mode.potential_times]
    exact (v.sharp ℏ z u a).const_mul c

def label (C : Cut) (v : Core) := C.T v.vector

theorem sharp_field (C : Cut) (v : Core) (ℏ : ℝ) (z : ℂ) (u a : ℝ) :
    Tendsto (fun n => ⟪probe C ℏ z u a n,label C v⟫_ℂ) atTop
      (𝓝 ((v.line (z.re,z.im)).potential ℏ u)) := by
  simp only [label,probe_T]
  exact v.sharp ℏ z u a

theorem norm_tensor (a : Longitudinal) (b : K) : ‖tensor a b‖ = ‖a‖ * ‖b‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),tensor_inner,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  change Real.sqrt (((‖a‖:ℂ)^2 * (‖b‖:ℂ)^2).re) = _
  rw [← mul_pow,← ofReal_mul,← ofReal_pow,ofReal_re,Real.sqrt_sq (by positivity)]

def left (b : K) : Longitudinal →L[ℂ] One := by
  let T : Longitudinal →ₗ[ℂ] One := {
    toFun a := tensor a b
    map_add' a c := by
      apply tensor_inner_ext
      intro f g
      rw [inner_add_right,tensor_inner,tensor_inner,tensor_inner,inner_add_right,add_mul]
    map_smul' r a := by
      apply tensor_inner_ext
      intro f g
      simp only [RingHom.id_apply,inner_smul_right,tensor_inner,mul_assoc] }
  exact T.mkContinuous ‖b‖ fun a => le_of_eq ((norm_tensor a b).trans (mul_comm _ _))

def right (a : Longitudinal) : K →L[ℂ] One := by
  let T : K →ₗ[ℂ] One := {
    toFun b := tensor a b
    map_add' := tensor_snd_add a
    map_smul' r b := by
      apply tensor_inner_ext
      intro f g
      simp only [RingHom.id_apply,inner_smul_right,tensor_inner,mul_left_comm] }
  exact T.mkContinuous ‖a‖ fun b => le_of_eq (norm_tensor a b)

theorem total : CyclicIsometry.Total vector := by
  intro x h
  apply tensor_total
  rintro ⟨a,b⟩
  have e : (right a).adjoint x = 0 := by
    have d : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane)) :=
      SchwartzMap.denseRange_toLpCLM (by norm_num)
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    refine d.induction_on ((right a).adjoint x)
      (p:=fun y => ⟪y,(right a).adjoint x⟫_ℂ = 0)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (fun g => ?_)
    have k : (left (g.toLp 2 volume)).adjoint x = 0 := by
      apply Mode.total
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact h (simple v g)
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪left (g.toLp 2 volume) a,x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right,k,inner_zero_right]
  change ⟪right a b,x⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right,e,inner_zero_right]

theorem label_total (C : Cut) : CyclicIsometry.Total (label C) := by
  intro x h
  apply C.T.symm.injective
  rw [map_zero]
  apply total
  intro v
  rw [← C.T.inner_map_map,C.T.apply_symm_apply]
  exact h v

end Core

end
end FromAxioms.NullStress
