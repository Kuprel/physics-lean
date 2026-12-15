import FromAxioms.WedgeBoost
import FromAxioms.WedgeDecay
import FromAxioms.StripTransforms

/-!
# Bisognano–Wichmann boundary values for the scalar covariance

The spectral assumptions are real. They express the forward cone,
tempered growth, boost invariance and invariance under a transverse
rotation by π. No restriction to one orbit or to a choice of mass is
needed. Splitting the rapidity equally between the two packets makes
their simultaneous half turns exchange the two orderings.
-/

namespace FromAxioms.WedgeCorrelation
noncomputable section
open WedgeWave WedgeTest WedgeDecay WedgeBoost ModularStrip MeasureTheory Complex
open scoped Real ComplexConjugate

structure Spectrum where
  μ : Measure X
  forward : ∀ᵐ p ∂μ, p ∈ cone
  tempered : ∃ n : ℕ, Integrable (weight n) μ
  invariant : ∀ s : ℝ, Measure.map (boost s) μ = μ
  rotation : Measure.map transverse μ = μ

variable (S : Spectrum) (f g : Test)

/-- The restriction to a free scalar of mass m. -/
def MassShell (m : ℝ) : Prop :=
  ∀ᵐ p ∂S.μ, 4 * p.1.1 * p.1.2 = m^2 + p.2.1^2 + p.2.2^2

def cov : ℂ := ∫ p, conj (packet f p 0) * packet g p 0 ∂S.μ

def correlation (z : ℂ) : ℂ := ∫ p, product f g p z ∂S.μ

theorem analytic_strip : Regular (correlation S f g) := by
  obtain ⟨n,hn⟩ := S.tempered
  apply StripIntegral.regular (continuous_product f g) _ (hn.const_mul (budget f g n))
  · filter_upwards [S.forward] with p hp z hz using majorant f g n hp hz
  filter_upwards [S.forward] with p hp
  exact (StripTransforms.reflect (regular f hp)).hol.differentiableOn.mul
    (regular g hp).hol.differentiableOn

theorem pull (m : X → X) (hc : Continuous m) (hm : Measure.map m S.μ = S.μ) :
    (∫ p, conj (packet f (m p) 0) * packet g (m p) 0 ∂S.μ) = cov S f g := by
  have c (a : Test) : Continuous (fun p => packet a p 0) := by
    have h : Continuous (fun p : X => (p,(0:ℂ))) := by fun_prop
    have e := (packet_cont a).comp h
    exact e
  have h := ((continuous_conj.comp (c f)).mul (c g)).aestronglyMeasurable
    (μ := Measure.map m S.μ)
  have e := integral_map (μ := S.μ) hc.measurable.aemeasurable h
  rw [hm] at e
  exact e.symm

theorem invariant (s : ℝ) : cov S (act s f) (act s g) = cov S f g := by
  unfold cov
  simp_rw [transport]
  exact pull S f g (boost s) (changeFrame s).continuous (S.invariant s)

theorem move (r s : ℝ) : cov S (act r f) (act s g) = cov S f (act (s-r) g) := by
  have h := invariant S f (act (s-r) g) r
  rwa [← act_add,show r + (s-r) = s by ring] at h

def rapidity (t : ℝ) := -2 * π * t

theorem left (t : ℝ) : correlation S f g (edge t) = cov S f (act (rapidity t) g) := by
  have he : conj (edge t) = edge (-t) := by simp [edge]
  rw [← show -π*t - -π*(-t) = rapidity t by unfold rapidity; ring,← move]
  simp only [correlation,product,he,real_packet,cov,transport]

theorem right (t : ℝ) : correlation S f g (1 + edge t) = cov S (act (rapidity t) g) f := by
  have he : conj (1 + edge t) = 1 + edge (-t) := by simp [edge]
  have e := pull S (act (-π*t) g) (act (-π*(-t)) f) transverse
    (by unfold transverse; fun_prop) S.rotation
  have d : cov S (act (-π*t) g) (act (-π*(-t)) f) = cov S (act (rapidity t) g) f := by
    conv_rhs => rw [← invariant S _ _ (-π*(-t)),← act_add,
      show -π*(-t) + rapidity t = -π*t by unfold rapidity; ring]
  rw [← d,← e]
  simp only [correlation,product,he,turn,starRingEnd_self_apply,real_packet,transport,mul_comm]

theorem boundary :
    Boundary (fun t => cov S f (act (rapidity t) g)) (fun t => cov S (act (rapidity t) g) f) :=
  ⟨correlation S f g,analytic_strip S f g,left S f g,right S f g⟩

theorem signs : cov S (-f) (-g) = cov S f g := by
  simp [cov,packet,integral_neg]

end
end FromAxioms.WedgeCorrelation
