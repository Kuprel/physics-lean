import physics.GravityDivergence

/-!
# The cubic curvature counterterm

The all-plus cut has at most one power of the squared transverse sine.
Its polynomial continuation is fixed by the longitudinal and transverse
configurations. On shell the symmetric cubic polynomial is unique up to
scale. Use the Einstein all-plus matrix element of the curvature cube
to normalize the local coupling.
-/
namespace Theory.GravityPhase
noncomputable section
open Filter Topology

def continueCut (s t u : ℝ) :=
  (1 - 4*t*u/s^2) * channel s 1 0 + (4*t*u/s^2) * channel s 0 1

theorem continuation {s : ℝ} (hs : s ≠ 0) (t u : ℝ) :
    continueCut s t u = crossedChannel s t u := by
  rw [continueCut,from_phase hs (by norm_num),from_phase hs (by norm_num)]
  unfold crossedChannel incident crossed
  field_simp
  ring

theorem physical {s a b : ℝ} (hs : s ≠ 0) (hab : a^2+b^2 = 1) :
    continueCut s (-incident s a) (-crossed s a) = channel s a b := by
  rw [continuation hs,from_phase hs hab]

def weight (s t u : ℝ) := -(GravitonBox.polynomial s t + GravitonBox.polynomial t u +
  GravitonBox.polynomial u s)/(s^2+t^2+u^2)

def diagrams (s t u : ℝ) := 2 * (Fintype.card (Fin 2) : ℝ) * weight s t u *
  (continueCut s t u + continueCut t u s + continueCut u s t)

theorem assemble {s t u : ℝ} (hk : s+t+u = 0) (hn : s*t*u ≠ 0) :
    diagrams s t u = logCut s t u := by
  have hs : s ≠ 0 := by intro e; simp [e] at hn
  have ht : t ≠ 0 := by intro e; simp [e] at hn
  have hu : u ≠ 0 := by intro e; simp [e] at hn
  rw [diagrams,weight,GravitonBox.all_plus hk,continuation hs,continuation ht,continuation hu,
    Fintype.card_fin,Nat.cast_ofNat,logCut]
  have h : 0 < s^2+t^2+u^2 := by positivity
  field_simp

/-- R maps an antisymmetric index pair to an antisymmetric index pair.
Write out the contraction with two raised and two lowered indices. -/
abbrev CurvatureTensor := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ
def riemannCube (R : CurvatureTensor) := Matrix.trace (R * R * R)

theorem contraction (R : CurvatureTensor) :
    riemannCube R = ∑ a, ∑ c, ∑ b, R a b * R b c * R c a := by
  simp only [riemannCube,Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]

/-- On-shell classification at degree three after the external helicity
phase is removed. -/
theorem cubic {s t u : ℝ} (hk : s+t+u = 0) (a b d : ℝ) :
    a*(s^3+t^3+u^3) + b*(s^2*(t+u)+t^2*(s+u)+u^2*(s+t)) + d*s*t*u =
      (3*a-3*b+d)*(s*t*u) := by
  rw [show u = -s-t by linarith]
  ring

/-- Tree-level insertion convention for the operator riemannCube.
The coefficient r is in units of (κ/2)²/(4π)⁴. -/
def insertion (r s t u : ℝ) := -60*r*(s*t*u)

/-- Match the change in renormalization scale to the four-dimensional
unitarity cuts with two propagating tensor polarizations. -/
def Unitarity (bare s t u : ℝ) : Prop :=
  Tendsto (fun ε => s*t*u*(regulated bare 1 ε - regulated bare 0 ε)) (𝓝[>] 0)
    (𝓝 (diagrams s t u))

variable {bare s t u : ℝ} (h : Unitarity bare s t u) (hk : s+t+u = 0) (hn : s*t*u ≠ 0)
include h hk hn

theorem required (L r : ℝ) :
    (∃ y, Tendsto (fun ε => regulated bare L ε + (insertion r s t u / (s*t*u))/ε)
      (𝓝[>] 0) (𝓝 y)) ↔ r = 209/1440 := by
  rw [Unitarity,assemble hk hn] at h
  rw [finite_iff,(determine h hk hn).2,insertion,mul_div_cancel_right₀ _ hn]
  constructor <;> intro e <;> linarith

/-- With invariant momenta rescaled together, no collection of terms
of degree ≤ 2 removes the pole. This holds even allowing an arbitrary
quadratic polynomial on the chosen ray. -/
theorem no_lower_orders (a b c r : ℝ)
    (cancelled : ∀ x : ℝ, 0 < x →
      (bare + single + double)*((x*s)*(x*t)*(x*u)) +
        a + b*x + c*x^2 + insertion r (x*s) (x*t) (x*u) = 0) :
    r = 209/1440 ∧ r ≠ 0 := by
  rw [Unitarity,assemble hk hn] at h
  simp only [(determine h hk hn).2,insertion] at cancelled
  have e : (209/24 - 60*r)*(s*t*u) = 0 := by
    linear_combination (cancelled 4 (by norm_num) - 3 * cancelled 3 (by norm_num) +
      3 * cancelled 2 (by norm_num) - cancelled 1 (by norm_num)) / 6
  have t := (mul_eq_zero.mp e).resolve_right hn
  constructor <;> linarith

end
end Theory.GravityPhase
