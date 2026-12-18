import math.PhotonIntegral
import math.PhotonKernel
import math.PhotonSetup

/-!
# Vacuum covariance from the massless Fourier integral

The two chiral pairings are invariant separately. On the chart the
integrand is a momentum polynomial, so a single invariant measure
handles both polarizations and all translated tests. Wick expansion
then gives every ordered vacuum moment.
-/
namespace Theory.MaxwellReadings
noncomputable section
open MeasureTheory SpinPoincare PhotonField
open scoped InnerProductSpace

def packet (f : Test) : Modes := WithLp.toLp 2 (launch f)

theorem pairing_integral (f k : Test) (b : Bool) :
    ⟪launch f b,launch k b⟫_ℂ =
      ∫ p, kernel f k b (cone p) ∂MaxwellPackets.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [chart_ae,launch_value f b,launch_value k b] with p hp a c
  rw [RCLike.inner_apply',a,c,kernel_cone _ _ _ hp]

theorem chiral_invariant (g : Lifted) (f k : Test) (b : Bool) :
    ⟪launch (testAction g f) b,launch (testAction g k) b⟫_ℂ =
      ⟪launch f b,launch k b⟫_ℂ := by
  rw [pairing_integral,pairing_integral,← PhotonCone.invariant g]
  apply integral_congr_ae
  filter_upwards [chart_ae] with p hp using kernel_frame g f k b hp

theorem packet_invariant (g : Lifted) (f k : Test) :
    ⟪packet (testAction g f),packet (testAction g k)⟫_ℂ = ⟪packet f,packet k⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun b _ => chiral_invariant g f k b

theorem pairing_formula (f k : Test) : receive f (launch k) = ⟪packet (adjointTest f),packet k⟫_ℂ :=
  probe_apply _ _

theorem pairing_invariant (g : Lifted) (f k : Test) :
    receive (testAction g f) (launch (testAction g k)) = receive f (launch k) := by
  rw [pairing_formula,pairing_formula,← covariant.adjoint,packet_invariant]

theorem moment_invariant {D : Detector} (e : D.emit = launch) (a : D.absorb = receive)
    (t : D.change = testAction) (g : Lifted) (l : List Test) :
    correlation D (l.map (D.change g)) = correlation D l := by
  apply invariant_iff.mpr _ l
  rw [e,a,t]
  exact pairing_invariant g

theorem vacuum_unitary {D : Detector} (e : D.emit = launch) (a : D.absorb = receive)
    (t : D.change = testAction) :
    ∃ U : Ordinary →* ((model D).F ≃ₗᵢ[ℂ] (model D).F),
      (∀ u, U u (WightmanDomain.Ω (model D)).val = (WightmanDomain.Ω (model D)).val) ∧
      ∀ (g : Lifted) (l : List realTests),
        U (projection g) ((model D).j (WightmanDomain.ket l)) =
          (model D).j (WightmanDomain.ket (l.map (frameTest (action_iff.mpr t) g))) :=
  unitary_of_pairs (action_iff.mpr t) (pairing_eq e a)
    fun g f k => moment_invariant e a t g [f,k]

end
end Theory.MaxwellReadings
