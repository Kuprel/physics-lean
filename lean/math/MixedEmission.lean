import math.ScalarLeg
import math.DiracMetric

/-!
# Mixed external states

For any list of scalar and Dirac states, construct the kinetic operator,
projection, current and mass-shell crossing for every input. The remaining
data are the hard experiment, on-shell external states and a physical
wave. The field equations then determine the full soft response.
-/
namespace Theory.SoftShell.Mixed
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology

inductive State (p : Four) (m : ℝ) where
  | scalar (u : ℂ)
  | spinor (u : Spinor) (h : Matrix.mulVec (dirac m p) u = 0)

namespace State
variable {p v : Four} {m : ℝ}

def Space : State p m → Type
  | .scalar _ => ℂ
  | .spinor _ _ => Spinor

instance (a : State p m) : NormedAddCommGroup a.Space := by
  cases a
  · exact inferInstanceAs (NormedAddCommGroup ℂ)
  · exact inferInstanceAs (NormedAddCommGroup Spinor)

instance (a : State p m) : NormedSpace ℂ a.Space := by
  cases a
  · exact inferInstanceAs (NormedSpace ℂ ℂ)
  · exact inferInstanceAs (NormedSpace ℂ Spinor)

instance (a : State p m) : CompleteSpace a.Space := by
  cases a
  · exact inferInstanceAs (CompleteSpace ℂ)
  · exact inferInstanceAs (CompleteSpace Spinor)

def value : (a : State p m) → a.Space
  | .scalar u => u
  | .spinor u _ => u

def leg (a : State p m) (hp : minkowski p p = -m^2) (hv : minkowski v v = 0)
    (ha : minkowski p v ≠ 0) (c : ℂ) (e : V) : Leg a.Space p v a.value c e := by
  cases a with
  | scalar u => exact Scalar.leg hp hv ha u c e
  | spinor u hu =>
    exact Dirac.symbol.leg (μ := Complex.I * m) (u := u)
      (by rw [hp, mul_pow, Complex.I_sq]; push_cast; ring)
      (by rw [Dirac.kinetic]; exact hu) hv ha c e

theorem projected (a : State p m) (hp : minkowski p p = -m^2) (hv : minkowski v v = 0)
    (ha : minkowski p v ≠ 0) (c : ℂ) (e : V) :
    (a.leg hp hv ha c e).P * (a.leg hp hv ha c e).P = (a.leg hp hv ha c e).P := by
  cases a with
  | scalar u => exact one_mul _
  | spinor u hu => exact Dirac.symbol.projector hv ha (Complex.I * m)
end State

structure Channel (ι : Type*) where
  p : ι → Four
  m : ι → ℝ
  q : Four
  s : ι → ℝ
  g : ι → ℂ
  state : ∀ i, State (p i) (m i)
  shell : ∀ i, minkowski (p i) (p i) = -(m i)^2
  sign : ∀ i, s i = 1 ∨ s i = -1
  away : ∀ i, minkowski (p i) q ≠ 0

namespace Channel
variable {ι : Type*} (d : Channel ι)

def u (i : ι) := (d.state i).value
def weight (i : ι) : ℂ := d.s i * d.g i

variable [Fintype ι]

def experiment (B : Hard d.u) (hq : minkowski d.q d.q = 0) (j : ℕ) (e : V) :
    Process d.u j e where
  p := d.p
  q := d.q
  m i := d.m i
  s := d.s
  g := d.g
  null := hq
  shell i := by rw [d.shell]; push_cast; ring
  sign := d.sign
  away := d.away
  leg i := (d.state i).leg (d.shell i) (by simp [map_smul, hq])
    (by rcases d.sign i with h | h <;> simp [h, d.away]) _ e
  hard := B

def Forced (B : Hard d.u) (hq : minkowski d.q d.q = 0) (j : ℕ) (e : V) :=
  let E := d.experiment B hq j e
  (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃! a, E.Signal t a) ∧
    ∀ A, E.Observed A →
      Expansion A (soft (j+1) d.weight (vec ∘ d.p) (vec d.q) e * B.H d.u)

theorem forced (B : Hard d.u) (hq : minkowski d.q d.q = 0) (j : ℕ) (e : V) :
    d.Forced B hq j e := by
  classical
  let E := d.experiment B hq j e
  refine ⟨E.unique ?_, fun A h => Process.Observed.expansion (B := E) h⟩
  intro i
  exact (d.state i).projected (d.shell i) (v := d.s i • d.q) (by simp [map_smul,hq])
    (by rcases d.sign i with hs | hs <;> simp [hs,d.away]) _ e

theorem photon (B : Hard d.u) (a : Four) (hq : d.q ≠ 0)
    (hw : candidate1 1 (-1) d.q a = 0) (hn : ¬ ∃ t : ℝ, a = t • d.q) :
    ∃ h : PremiseLinks.MasslessTransverse minkowski d.q a, d.Forced B h.1 0 (vec a) :=
  ⟨RadiativeModes.photon d.q a hq hw hn, d.forced B _ _ _⟩

theorem graviton (B : Hard d.u) {e : V} (w : Dirac.Wave d.q e) :
    ∃ h : minkowski d.q d.q = 0, mink (vec d.q) e = 0 ∧ mink e e = 0 ∧ d.Forced B h 1 e :=
  ⟨w.constraints.1, w.constraints.2.1, w.constraints.2.2, d.forced B _ _ _⟩

end Channel
end
end Theory.SoftShell.Mixed
