import math.PhotonShell
import math.PhotonInterference
import math.PhotonState

/-!
# The canonical photon creation and absorption maps

Restriction of the Fourier transform to the future light cone defines
a vector in the one-particle space for every spacetime Schwartz test.
The negative frequency integral is then forced by the adjoint and the
Hilbert inner product. Both maps are unique with these representatives.
-/
namespace Theory.MaxwellReadings
noncomputable section
open MeasureTheory SpinFrame SpinPoincare MaxwellModes Matrix PhotonField
open scoped SchwartzMap InnerProductSpace ComplexConjugate

theorem amplitude_sum (f k : Test) (b : Bool) (p : Point) :
    amplitude (f+k) b 1 p = amplitude f b 1 p + amplitude k b 1 p := by
  have h : testMatrix (f+k) b (cone p) = testMatrix f b (cone p) + testMatrix k b (cone p) := by
    ext i j
    simp [testMatrix,symbol]
  simp only [amplitude,shell_matrix,h,add_mul,trace_add]

theorem amplitude_scale (c : ℂ) (f : Test) (b : Bool) (p : Point) :
    amplitude (c • f) b 1 p = c * amplitude f b 1 p := by
  have h : testMatrix (c • f) b (cone p) = c • testMatrix f b (cone p) := by
    ext i j
    simp [testMatrix,symbol_smul]
  simp only [amplitude,shell_matrix,h,smul_mul_assoc,trace_smul,smul_eq_mul]

def launch : Test →ₗ[ℂ] One where
  toFun f := fun b => (amplitude_mem f b).toLp _
  map_add' f k := by
    funext b
    apply Lp.ext
    refine (amplitude_mem (f+k) b).coeFn_toLp.trans (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_add ((amplitude_mem f b).toLp _) ((amplitude_mem k b).toLp _)).symm)
    filter_upwards [(amplitude_mem f b).coeFn_toLp,(amplitude_mem k b).coeFn_toLp] with p e h
    rw [Pi.add_apply,e,h,amplitude_sum]
  map_smul' c f := by
    funext b
    apply Lp.ext
    refine (amplitude_mem (c • f) b).coeFn_toLp.trans (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_smul c ((amplitude_mem f b).toLp _)).symm)
    filter_upwards [(amplitude_mem f b).coeFn_toLp] with p e
    rw [Pi.smul_apply,e,amplitude_scale,smul_eq_mul]

theorem launch_value (f : Test) (b : Bool) :
    ∀ᵐ p ∂MaxwellPackets.μ, launch f b p = amplitude f b 1 p :=
  (amplitude_mem f b).coeFn_toLp

def receive : Test →ₗ[ℂ] Module.Dual ℂ One where
  toFun f := probe (launch (adjointTest f))
  map_add' f k := by
    apply LinearMap.ext
    intro y
    simp only [adjoint_sum,map_add,LinearMap.add_apply,probe_apply,WithLp.toLp_add,
      inner_add_left]
  map_smul' c f := by
    apply LinearMap.ext
    intro y
    change probe (launch (adjointTest (c • f))) y = c * probe (launch (adjointTest f)) y
    rw [adjoint_scale,map_smul,probe_apply,probe_apply,WithLp.toLp_smul,inner_smul_left,
      starRingEnd_self_apply]

theorem receive_value (f : Test) (y : One) :
    receive f y = ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ := by
  change probe (launch (adjointTest f)) y = _
  rw [probe_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro b _
  change ⟪launch (adjointTest f) b,y b⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [launch_value (adjointTest f) b] with p hp
  rw [RCLike.inner_apply',hp,amplitude_adjoint,starRingEnd_self_apply,mul_comm]

theorem launch_iff {D : Detector} :
    (∀ f b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p) ↔ D.emit = launch := by
  constructor
  · intro h
    apply LinearMap.ext
    intro f
    funext b
    apply Lp.ext
    filter_upwards [h f b,launch_value f b] with p hp ep using hp.trans ep.symm
  · intro e
    rw [e]
    exact launch_value

theorem receive_iff {D : Detector} :
    (∀ f y, D.absorb f y = ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ) ↔
      D.absorb = receive := by
  constructor
  · intro h
    exact LinearMap.ext fun f => LinearMap.ext fun y => (h f y).trans (receive_value f y).symm
  · intro e
    rw [e]
    exact receive_value

end
end Theory.MaxwellReadings
