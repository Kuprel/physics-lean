import math.CliffordLeg
import math.ExternalFactorization
import math.RadiativeModes

/-!
# The external-leg theorem for the physical Dirac matrices

Express the measured first variation directly in the matrix notation
of QEDScattering. In particular, no projection, inverse, pole, external
residue or Ward identity has to be supplied by the experiment.
-/
namespace Theory.SoftShell.Dirac
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology Matrix

def gamma : V →L[ℂ] Op Spinor :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj i : V →L[ℂ] ℂ).smulRight
    (LinearMap.toContinuousLinearMap (Soft.gam i).mulVecLin)

theorem gamma_real (a : Four) (u : Spinor) :
    gamma (vec a) u = Soft.slash Soft.gam a *ᵥ u := by
  rw [gamma, Soft.slash, Matrix.sum_mulVec, _root_.sum_apply,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (a i : ℂ) • (Soft.gam i *ᵥ u) = _
  rw [smul_mulVec, Complex.coe_smul]

def symbol : Symbol Spinor where
  C := gamma
  square a := by
    apply ContinuousLinearMap.ext
    intro u
    rw [mul_apply_eq_comp, gamma_real, gamma_real, mulVec_mulVec,
      (QED.dirac_square_iff_clifford Soft.gam).mpr Soft.gam_clifford a,
      dot_minkowski, smul_mulVec, one_mulVec, _root_.smul_apply, one_apply_eq_self]

theorem kinetic (m : ℝ) (p : Four) (u : Spinor) :
    symbol.D p (Complex.I * m) u = dirac m p *ᵥ u := by
  rw [Symbol.D, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, dirac, sub_mulVec,
    smul_mulVec, one_mulVec]
  exact congrArg (· - (Complex.I * m) • u) (gamma_real p u)

theorem current (m : ℝ) (p a : Four) (g : ℂ) (u : Spinor) :
    HasDerivAt (fun z : ℝ => dirac m (p + z • a) *ᵥ (g • u))
      (g • (Soft.slash Soft.gam a *ᵥ u)) 0 := by
  have h := symbol.variation p a (Complex.I * m) g u
  simp only [kinetic] at h
  rw [← gamma_real, ← map_smul]
  exact h

variable {ι : Type*} [Fintype ι]

structure Data (ι : Type*) where
  p : ι → Four
  q : Four
  m : ι → ℝ
  s : ι → ℝ
  g : ι → ℂ
  u : ι → Spinor
  shell : ∀ i, minkowski (p i) (p i) = -(m i)^2
  state : ∀ i, dirac (m i) (p i) *ᵥ u i = 0
  sign : ∀ i, s i = 1 ∨ s i = -1
  away : ∀ i, minkowski (p i) q ≠ 0

namespace Data
variable (d : Data ι)

def experiment (B : Hard d.u) (hq : minkowski d.q d.q = 0) (j : ℕ) (e : V) :
    Process d.u j e where
  p := d.p
  q := d.q
  s := d.s
  m i := d.m i
  g := d.g
  null := hq
  shell i := by rw [d.shell]; push_cast; ring
  sign := d.sign
  away := d.away
  leg i := symbol.leg (μ := Complex.I * d.m i)
    (by rw [d.shell, mul_pow, Complex.I_sq]; push_cast; ring)
    (by rw [kinetic]; exact d.state i)
    (by simp [map_smul, hq])
    (by rcases d.sign i with h | h <;> simp [h, d.away]) _ e
  hard := B

/-- The incoming data and the matrix field equation suffice to define
the observable. In particular its definition contains no sum over legs. -/
def Signal (B : Hard d.u) (F : ι → Spinor) (t : ℝ) (a : ℂ) : Prop :=
  ∃ x : ℝ → ι → Spinor, ∃ y, x 0 = d.u ∧ HasDerivAt x y 0 ∧
    (∀ i, HasDerivAt (fun z : ℝ =>
      dirac (d.m i) (d.p i + t • d.s i • d.q) *ᵥ (x z i - d.u i) - z • F i) 0 0) ∧
    HasDerivAt (fun z => B.read t (z, x z)) a 0

def coupling (j : ℕ) (e : V) (i : ι) :=
  (d.g i * mink (vec (d.p i)) e ^ j) • gamma e (d.u i)

theorem field (B : Hard d.u) (hq : minkowski d.q d.q = 0)
    (j : ℕ) (e : V) (t : ℝ) (a : ℂ) :
    d.Signal B (d.coupling j e) t a ↔ (d.experiment B hq j e).Signal t a := by
  classical
  let E := d.experiment B hq j e
  have hop (i : ι) (x : Spinor) : E.operator t i x =
      dirac (d.m i) (d.p i + t • d.s i • d.q) *ᵥ x := kinetic _ _ _
  have hs (i : ι) : E.drive t i = d.coupling j e i := (gamma e).map_smul _ _
  change _ ↔ E.Signal _ _
  simp only [Signal, Process.Signal, hop, hs]
  rfl

def weights (i : ι) : ℂ := d.s i * d.g i

def Forced (B : Hard d.u) (F : ℝ → ι → Spinor) (r : ℂ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃! a, d.Signal B (F t) t a) ∧
  ∀ A : ℝ → ℂ, (∀ᶠ t in 𝓝[>] (0 : ℝ), d.Signal B (F t) t (A t)) → Expansion A r

theorem forced (B : Hard d.u) (hq : minkowski d.q d.q = 0)
    (j : ℕ) (e : V) {F : ℝ → ι → Spinor} (h : ∀ t, F t = d.coupling j e) :
    d.Forced B F (soft (j+1) d.weights (vec ∘ d.p) (vec d.q) e * B.H d.u) := by
  classical
  let E := d.experiment B hq j e
  have he (t : ℝ) : d.Signal B (F t) t = E.Signal t := by
    rw [h]
    exact funext fun a => propext (d.field B hq j e t a)
  simp only [Forced, he]
  refine ⟨E.unique ?_, fun A ha => Process.Observed.expansion (B := E) ha⟩
  intro i
  exact symbol.projector (p := d.p i) (v := d.s i • d.q)
    (by simp [map_smul,hq]) (by rcases d.sign i with hs | hs <;> simp [hs,d.away])
    (Complex.I * d.m i)

/-- Maxwell's equation supplies both the massless dispersion relation
and transversality. The driving term is the Dirac variation above. -/
theorem photon (B : Hard d.u) (a : Four) (hq : d.q ≠ 0) (hw : candidate1 1 (-1) d.q a = 0)
    (hn : ¬ ∃ t : ℝ, a = t • d.q) :
    PremiseLinks.MasslessTransverse minkowski d.q a ∧
    d.Forced B (fun _ i => d.g i • (Soft.slash Soft.gam a *ᵥ d.u i))
      (soft 1 d.weights (vec ∘ d.p) (vec d.q) (vec a) * B.H d.u) := by
  have hp := RadiativeModes.photon d.q a hq hw hn
  refine ⟨hp, d.forced B hp.1 0 (vec a) ?_⟩
  intro t
  funext i
  simp [coupling, gamma_real]

/-- Symmetrizing the two adjacent momenta gives the metric insertion
for a traceless helicity polarization. -/
def stress (e : V) (t : ℝ) (i : ι) :=
  (d.g i * ((mink (vec (d.p i)) e +
    mink (shifted (vec (d.p i)) (vec d.q) (d.s i) t) e) / 2)) • gamma e (d.u i)

theorem metric (B : Hard d.u) (e : V) (hq : minkowski d.q d.q = 0)
    (he : mink (vec d.q) e = 0) :
    d.Forced B (d.stress e) (soft 2 d.weights (vec ∘ d.p) (vec d.q) e * B.H d.u) := by
  apply d.forced B hq 1 e
  intro t
  funext i
  rw [stress, coupling, TreePoles.transverse _ _ _ he, pow_one, add_self_div_two]

end Data
end
end Theory.SoftShell.Dirac
