import Mathlib
import math.Irreducible

/-!
# A two-level system as an energy source and a clock

The same excited-state probability enters a Hamiltonian expectation
and a self-transition. The initial relative phase is arbitrary.
The elapsed phase may depend on any differentiable parameter.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

open scoped ComplexConjugate

def phase (θ : ℝ) : ℂ := Complex.exp (-(θ:ℂ)*Complex.I)

theorem phase_unit (θ : ℝ) : Complex.normSq (phase θ) = 1 := by
  rw [Complex.normSq_eq_norm_sq,phase,Complex.norm_exp]
  simp

theorem phase_re (θ : ℝ) : (phase θ).re = cos θ := by
  simp [phase,Complex.exp_re]

theorem phase_sum (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_rate {θ : ℝ → ℝ} {ω t : ℝ} (d : HasDerivAt θ ω t) :
    HasDerivAt (fun s => phase (θ s)) (-Complex.I*ω*phase (θ t)) t := by
  apply ((d.ofReal_comp.neg.mul_const Complex.I).cexp).congr_deriv
  simp only [Pi.neg_apply,phase]
  ring

structure Spin where
  ground : ℂ
  excited : ℂ
  normalized : Complex.normSq ground + Complex.normSq excited = 1

/-- Return probability for population p and phase change x. -/
def fringe (p x : ℝ) := 1-2*p*(1-p)*(1-cos x)

theorem valid {p : ℝ} (h : p ∈ Icc (0:ℝ) 1) (x : ℝ) : fringe p x ∈ Icc (0:ℝ) 1 := by
  have p₀ := h.1
  have p₁ := sub_nonneg.mpr h.2
  have c : 0 ≤ 1-cos x := sub_nonneg.mpr (cos_le_one _)
  have u : 0 ≤ 2*p*(1-p) := by positivity
  constructor
  · rw [fringe]
    nlinarith only [mul_nonneg u (show 0 ≤ 1+cos x by linarith [neg_one_le_cos x]),
      sq_nonneg (2*p-1)]
  exact sub_le_self _ (mul_nonneg u c)

namespace Spin
variable (s : Spin)

def chance := Complex.normSq s.excited

theorem range : s.chance ∈ Icc (0:ℝ) 1 :=
  ⟨Complex.normSq_nonneg _,s.normalized ▸ le_add_of_nonneg_left (Complex.normSq_nonneg _)⟩

def overlap (w : Spin) := conj s.ground * w.ground + conj s.excited * w.excited

def transition (w : Spin) := Complex.normSq (s.overlap w)

def turn (θ : ℝ) : Spin where
  ground := s.ground
  excited := phase θ * s.excited
  normalized := by rw [Complex.normSq_mul,phase_unit,one_mul,s.normalized]

theorem same (θ : ℝ) : (s.turn θ).chance = s.chance := by
  simp [chance,turn,phase_unit]

theorem preserve (w : Spin) (θ : ℝ) :
    (s.turn θ).overlap (w.turn θ) = s.overlap w := by
  have u : conj (phase θ) * phase θ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,phase_unit,Complex.ofReal_one]
  simp only [overlap,turn,map_mul]
  linear_combination conj s.excited * w.excited * u

theorem initial : s.turn 0 = s := by simp [turn,phase]

theorem compose (x y : ℝ) : (s.turn x).turn y = s.turn (x+y) := by
  simp only [turn,phase_sum,mul_assoc,mul_left_comm]

theorem amplitude (x : ℝ) :
    s.overlap (s.turn x) = ((1-s.chance:ℝ):ℂ) + s.chance*phase x := by
  have h : 1-s.chance = Complex.normSq s.ground := by
    rw [chance,sub_eq_iff_eq_add,s.normalized]
  rw [h,chance,Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self]
  simp only [overlap,turn]
  ring

theorem born (x : ℝ) : s.transition (s.turn x) = fringe s.chance x := by
  rw [transition,amplitude,Complex.normSq_add,Complex.normSq_mul,phase_unit,
    Complex.normSq_ofReal,Complex.normSq_ofReal]
  simp [Complex.mul_re,phase_re,fringe]
  ring

/-- Expectation of diag(0,E). -/
def energy (E : ℝ) := (conj s.excited * (E*s.excited)).re

theorem mean (E : ℝ) : s.energy E = E*s.chance := by
  rw [energy,mul_left_comm,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,
    Complex.ofReal_re]
  rfl

theorem equations {θ : ℝ → ℝ} {N E t : ℝ} (d : HasDerivAt θ (N*E) t) :
    HasDerivAt (fun u => (s.turn (θ u)).ground) 0 t ∧
    HasDerivAt (fun u => (s.turn (θ u)).excited)
      (-Complex.I*N*(E*(s.turn (θ t)).excited)) t := by
  refine ⟨hasDerivAt_const _ _,((phase_rate d).mul_const _).congr_deriv ?_⟩
  simp only [Complex.ofReal_mul,turn]
  ring

def prepare (p : ℝ) (h : p ∈ Icc (0:ℝ) 1) : Spin where
  ground := √(1-p)
  excited := √p
  normalized := by
    rw [Complex.normSq_ofReal,Complex.normSq_ofReal,mul_self_sqrt (sub_nonneg.mpr h.2),
      mul_self_sqrt h.1]
    ring

theorem realizes (p : ℝ) (h : p ∈ Icc (0:ℝ) 1) : (prepare p h).chance = p := by
  simp only [chance,prepare,Complex.normSq_ofReal,mul_self_sqrt h.1]

end Spin

end
end Theory.EventGeometry.Feedback
