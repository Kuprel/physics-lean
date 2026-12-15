import FromAxioms.DiracHelicity

/-!
# The spin-two source from a frame variation

Perturb the local momentum frame by a helicity wave. Verify its metric
and vary the symmetric Dirac kinetic term, averaging the two momenta
meeting at the insertion. The resulting source is the one used in the
external field equation. All coefficients are complexified, with a real
variation parameter.
-/
namespace FromAxioms.SoftShell.Dirac
noncomputable section
open HigherSpin TreePoles Emission Filter Topology

def deform (e : V) (g : ℂ) (z : ℝ) (p : V) := p + ((z : ℂ) * g * mink p e) • e

theorem symmetric (a b : V) : mink a b = mink b a := by unfold mink; ring

theorem metric_change {e : V} (he : mink e e = 0) (g : ℂ) (z : ℝ) (p r : V) :
    mink (deform e g z p) (deform e g z r) =
      mink p r + (z : ℂ) * (2 * g * mink p e * mink r e) := by
  rw [deform, deform, mink_add_smul, symmetric (_ + _) r, mink_add_smul,
    symmetric r p, symmetric (_ + _) e, mink_add_smul, he, symmetric e p]
  ring

variable {ι : Type*} (d : Data ι)

/-- Symmetric kinetic symbol in the perturbed frame, with the mass
term unchanged. -/
def Data.kineticTerm (e : V) (t : ℝ) (i : ι) (z : ℝ) :=
  let p := vec (d.p i)
  let r := shifted p (vec d.q) (d.s i) t
  let f := deform e (d.g i) z
  (2 : ℂ)⁻¹ • (gamma (f p) (d.u i) + gamma (f r) (d.u i)) -
    (Complex.I * d.m i) • d.u i

theorem Data.variation (e : V) (t : ℝ) (i : ι) :
    HasDerivAt (d.kineticTerm e t i) (d.stress e t i) 0 := by
  have he (z : ℝ) : d.kineticTerm e t i z =
      d.kineticTerm e t i 0 + z • d.stress e t i := by
    simp only [Data.kineticTerm, deform, Data.stress, Complex.ofReal_zero,
      zero_mul, zero_smul, add_zero, map_add, map_smul, add_apply, smul_apply,
      ← Complex.coe_smul]
    module
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const (d.stress e t i)).const_add
    (d.kineticTerm e t i 0)
  rw [funext he]
  simpa only [one_smul] using! hd

/-- The input to this version is the derivative of the perturbed
kinetic term. Both the vertex and the pole are computed. -/
theorem Data.metric_response [Fintype ι] (B : Hard d.u) {e : V} (w : Wave d.q e) :
    d.Forced B (fun t i => deriv (d.kineticTerm e t i) 0)
      (soft 2 d.weights (vec ∘ d.p) (vec d.q) e * B.H d.u) := by
  simp only [(d.variation e _ _).deriv]
  exact (d.graviton B w).2.2

end
end FromAxioms.SoftShell.Dirac
