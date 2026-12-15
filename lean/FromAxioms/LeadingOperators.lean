import FromAxioms.ExchangeVertices
import FromAxioms.MatterVertices
import FromAxioms.MetricGaugeTerm

/-!
# Allowed field counts at dimension at most four

The sector here uses first covariant derivatives on matter, undifferentiated
field strengths and curvature, at most two derivatives in total, and
metric contractions for spacetime tensors. Count whole field strengths as
one derivative each. The count is a necessary test, independent of the
values of the couplings. In particular R times the doublet norm survives.
-/
namespace FromAxioms.LeadingOperators
open ExchangeVertices AllParticles ParticleExchange SpinParticle Wigner
open MatterVertices Charges
noncomputable section

section Particles

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {A : Type*} [Ring A] [Algebra ℂ A]
    (U : ∀ i, SharpMass.Action (H i)) (hu : ∀ i, SharpMass.Eligible (U i))
    (ε : ι → ℂ) (p : ∀ i l, Represents (U i) l → Probe A (index l) (ε i))
    (V : MultilinearMap ℂ H ℂ) (hv : ∃ w, V w ≠ 0)
    (sym : ∀ w, V (fun i => U i fullTurn (w i)) = V w)

include hu p hv sym

theorem classified : Even (oddLegs ε) := by
  have hex (i : ι) : ∃ l, Represents (U i) l := ((all_particles (U i)).mp (hu i)).exists
  choose l hl using hex
  apply ExchangeVertices.parity (fun i => index (l i)) ε (fun i => p i _ (hl i)) V hv
  intro w
  simpa only [turn (hl _)] using sym w

theorem matter (d h f r : ℕ) (positive : 0 < oddLegs ε)
    (dim : 3*oddLegs ε + 2*d + 2*h + 4*f + 4*r ≤ 8) :
    oddLegs ε = 2 ∧ f = 0 ∧ r = 0 ∧ d+h ≤ 1 := by
  obtain ⟨k,hk⟩ := classified U hu ε p V hv sym
  omega

theorem nondifferentiated {q e : ℝ} (hc : Consistent (family q e))
    (i j : Weyl) (s : Option HiggsTerms.Scalar) (f r : ℕ) (positive : 0 < oddLegs ε)
    (dim : 3*oddLegs ε + 2*s.toList.length + 4*f + 4*r ≤ 8)
    (neutral : y q e i + y q e j + scalarY s = 0) :
    oddLegs ε = 2 ∧ f = 0 ∧ r = 0 ∧ s ≠ none ∧ (oriented i j s ∨ oriented j i s) := by
  obtain ⟨hn,hf,hr,_⟩ := matter U hu ε p V hv sym 0 s.toList.length f r positive (by omega)
  have h := (pairs hc i j s).mp neutral
  refine ⟨hn,hf,hr,?_,h⟩
  rintro rfl
  simp [oriented] at h

end Particles

/-- The dual and undualized Weyl slots of a covariant kinetic term
must be from the same species. Family indices are unrestricted. -/
theorem kinetic {q e : ℝ} (hc : Consistent (family q e)) (i j : Weyl) :
    -y q e i + y q e j = 0 ↔ i = j := by
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp hc
  cases i <;> cases j <;>
    norm_num [y,HiggsTerms.left,HiggsTerms.right,neutrino,down] <;> decide

open Matrix FirstOrderAction

/-- A nonzero component of a scalar monomial. The weak central element
acts once per doublet. Every free spacetime slot belongs to a metric
pair. With a lone two-form and no differentiated scalar the two slots
must be paired with each other. -/
def scalarTest (d h f r : ℕ) (v : ℂ) :=
  v ≠ 0 ∧ (-1:ℂ)^h * v = v ∧ (∃ k, d + 2*f + 4*r = 2*k) ∧
  (f = 1 → d = 0 → r = 0 → ∃ (gi F : Mat 4 ℂ) (c : ℂ),
    giᵀ = gi ∧ Fᵀ = -F ∧ v = c * pair gi F)

theorem bosonic (d h f r : ℕ) (v : ℂ) (hv : scalarTest d h f r v)
    (jets : d ≤ h) (order : d+f+2*r ≤ 2) (dim : d+h+2*f+2*r ≤ 4) :
    (d = 0 ∧ f = 0 ∧ r = 0 ∧ (h = 0 ∨ h = 2 ∨ h = 4)) ∨
    (d = 0 ∧ f = 0 ∧ r = 1 ∧ (h = 0 ∨ h = 2)) ∨
    (d = 2 ∧ f = 0 ∧ r = 0 ∧ h = 2) ∨
    (d = 0 ∧ f = 2 ∧ r = 0 ∧ h = 0) := by
  obtain ⟨hn,hc,⟨k,hk⟩,hp⟩ := hv
  obtain ⟨m,hm⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp
    ((mul_eq_right₀ hn).mp hc)
  have hf : f ≠ 1 := by
    intro he
    obtain ⟨gi,F,c,hg,ha,heq⟩ := hp he (by omega) (by omega)
    exact hn (by rw [heq,MetricGaugeTerm.trace_zero gi F hg ha,mul_zero])
  omega

end
end FromAxioms.LeadingOperators
