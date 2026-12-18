import math.PhotonFrameContinuity
import math.PhotonSpectrum
import math.L2Orbit

/-!
# Strong continuity of the full Poincaré action

Start with pointwise convergence of transformed amplitudes. Conservation
of the chiral norms gives strong L² continuity; the covering map then
removes the spinor choice. Wick's formula propagates continuity to all
vacuum words and hence to the full field representation.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open MeasureTheory SpinFrame SpinPoincare WightmanDomain
open scoped InnerProductSpace

theorem chiral_continuous (f : Test) (b : Bool) :
    Continuous (fun g : Lifted => launch (testAction g f) b) := by
  let _ : FirstCountableTopology Lifted :=
    (coordinates spinFrames).isEmbedding.isInducing.firstCountableTopology
  apply L2Orbit.continuous _ (fun g => amplitude (testAction g f) b 1)
    (fun g => launch_value _ _) (ae_of_all _ (amplitude_motion f b))
  intro g k
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
    chiral_invariant,chiral_invariant]

theorem packet_continuous (f : Test) :
    Continuous (fun g : Ordinary => packet (ordinaryAction g f)) := by
  apply (SpinPoincare.covering.isQuotientMap SpinPoincare.onto).continuous_iff.mpr
  simp only [Function.comp_def,ordinary_action]
  exact (PiLp.continuous_toLp 2 (fun _ : Bool => MaxwellPackets.H)).comp
    (continuous_pi (fun b => chiral_continuous f b))

theorem mode_continuous : CyclicIsometry.Strong modeAction :=
  mode_implements.strong (f := id) packet_continuous

theorem correlations_continuous (l r : List realTests) :
    Continuous (fun g : Ordinary => state.W (l ++ r.map (g • ·))) :=
  GaussianBlocks.continuous ψ (fun g : Ordinary => (g • ·))
    (fun i => packet_continuous i) l r

theorem strongly_continuous : CyclicIsometry.Strong spacetime.U :=
  spacetime.strong_continuity correlations_continuous

end
end Theory.MaxwellReadings.Radiation
