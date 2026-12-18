import math.PhotonSupport
import math.ConvolutionSupport
import math.ConicalSum
import math.PhotonVacuumLine

/-!
# Exact joint energy–momentum spectrum of the free Maxwell vacuum representation

A single test, applied twice with the vacuum component subtracted,
can see every future-directed four-momentum up to any prescribed
energy. One application of that same test sees the null boundary.
No closure over different states is needed to obtain each point.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open MeasureTheory SpinFrame WightmanDomain PhotonCone JointMomentum
open scoped InnerProductSpace

def pair (f : realTests) : space.F := GaussianParticles.double ψ space f

theorem pair_orthogonal (f : realTests) : ⟪ground,pair f⟫_ℂ = 0 :=
  IsolatedMass.orthogonal (normalized space) _

theorem pair_law (f : realTests) :
    let μ := law evolution (single f)
    law evolution (pair f) = (μ ∗ μ) + (μ ∗ μ) :=
  GaussianParticles.double_law ψ translation word_continuous f

theorem inside (x : space.F) : (law evolution x).support ⊆ FutureSpectrum.cone :=
  Measure.support_subset_of_isClosed FutureSpectrum.closed (spectrum x)

theorem band (R : ℝ) :
    ∃ f : realTests, ∀ p : Four, p 0 ≤ R →
      (p ∈ (law evolution (single f)).support ↔ p ∈ nullFront) ∧
      (p ∈ (law evolution (pair f)).support ↔ p ∈ FutureSpectrum.cone) := by
  obtain ⟨f,h⟩ := single_band R
  refine ⟨f,fun p hp => ⟨⟨fun e => massless f e,fun e =>
    h p e ((norm_eq e).trans_le hp)⟩,⟨fun e => inside _ e,?_⟩⟩⟩
  intro e
  obtain ⟨a,ha,b,hb,rfl⟩ := decompose e
  rw [Pi.add_apply] at hp
  have va := h a ha ((norm_eq ha).trans_le (by linarith [hb.1]))
  have vb := h b hb ((norm_eq hb).trans_le (by linarith [ha.1]))
  rw [pair_law,Measure.support_add]
  exact Or.inl (ConvolutionSupport.add va vb)

theorem single_iff (p : Four) :
    (∃ f, p ∈ (law evolution (single f)).support) ↔ p ∈ nullFront := by
  obtain ⟨f,h⟩ := band (p 0)
  exact ⟨by rintro ⟨k,e⟩; exact massless k e,fun e => ⟨f,(h _ le_rfl).1.mpr e⟩⟩

theorem joint_spectrum (p : Four) :
    (∃ x : space.F, p ∈ (law evolution x).support) ↔ p ∈ FutureSpectrum.cone := by
  obtain ⟨f,h⟩ := band (p 0)
  exact ⟨by rintro ⟨x,e⟩; exact inside x e,fun e => ⟨pair f,(h _ le_rfl).2.mpr e⟩⟩

end
end Theory.MaxwellReadings.Radiation
