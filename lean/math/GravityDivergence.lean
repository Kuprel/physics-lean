import math.GravitonPhase

/-!
# Scale dependence and the dimensionally regulated two-loop pole

Work in the identical-helicity channel. Strip i(κ/2)⁶/(4π)⁴ and the
external helicity phase. The bare residue is unknown. Determine it
from the cut, including the different scale factors of diagrams with
one and two Gauss–Bonnet insertions. No value for the net pole is assumed.
-/
namespace Theory.GravityPhase
noncomputable section
open Real Filter Topology

def crossedChannel (s t u : ℝ) := s*(s^2-6*t*u)

/-- Polynomial continuation of a channel from its physical region. -/
theorem from_phase {s a b : ℝ} (hs : s ≠ 0) (hab : a^2+b^2 = 1) :
    channel s a b = crossedChannel s (-incident s a) (-crossed s a) :=
  invariant_form hs hab

/-- Either side of the cut can carry the loop. There are two metric
polarizations, and the loop polynomial has the denominator in all_plus. -/
def logCut (s t u : ℝ) := 2 * 2 / 240 *
  (crossedChannel s t u + crossedChannel t u s + crossedChannel u s t)

theorem three_channels {s t u : ℝ} (h : s+t+u = 0) :
    logCut s t u = -(s*t*u)/4 := by
  have e : u = -s-t := by linarith
  rw [e]
  unfold logCut crossedChannel
  ring

/-- The three input numbers are the one-loop Euler-density coefficient
and the single- and double-insertion matrix elements, respectively.
ε = (4−D)/2 and the scheme is minimal subtraction. -/
def gb : ℝ := 53/90
def single : ℝ := gb * (2*13/15)
def double : ℝ := 24*gb^2

def numerator (bare L ε : ℝ) :=
  bare * exp (2*ε*L) + single * exp (ε*L) + double

/-- L is ln μ² relative to a reference scale. -/
def regulated (bare L ε : ℝ) := numerator bare L ε / ε

theorem residue (bare L : ℝ) :
    Tendsto (fun ε => ε * regulated bare L ε) (𝓝[>] 0) (𝓝 (bare + single + double)) := by
  have l := (show Continuous (numerator bare L) by unfold numerator; fun_prop).tendsto 0
  rw [show numerator bare L 0 = bare + single + double by simp [numerator]] at l
  refine (l.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [regulated,mul_div_cancel₀ _ (show 0 < ε from he).ne']

theorem scale (bare L : ℝ) :
    Tendsto (fun ε => regulated bare L ε - regulated bare 0 ε) (𝓝[>] 0)
      (𝓝 ((2*bare + single)*L)) := by
  have h : HasDerivAt (numerator bare L) ((2*bare+single)*L) 0 := by
    have e := hasDerivAt_id' (0:ℝ)
    refine ((((((e.const_mul 2).mul_const L).exp.const_mul bare).add
      ((e.mul_const L).exp.const_mul single))).add_const double).congr_deriv ?_
    simp
    ring
  refine h.tendsto_slope_zero_right.congr fun ε => ?_
  simp only [regulated,numerator,zero_add,zero_mul,mul_zero,exp_zero,mul_one,smul_eq_mul]
  ring

/-- Identification of the scale change with the subtracted massless
unitarity cuts. The real numbers s,t,u are nonexceptional invariants.
The dimensionless bare residue is normalized by stu. -/
def Matches (bare s t u : ℝ) : Prop :=
  Tendsto (fun ε => s*t*u*(regulated bare 1 ε - regulated bare 0 ε)) (𝓝[>] 0)
    (𝓝 (logCut s t u))

variable {bare s t u : ℝ}

theorem determine (h : Matches bare s t u) (hk : s+t+u = 0) (hn : s*t*u ≠ 0) :
    bare = -3431/5400 ∧ bare+single+double = 209/24 := by
  have a := tendsto_nhds_unique h ((scale bare 1).const_mul (s*t*u))
  rw [three_channels hk,show -(s*t*u)/4 = (s*t*u)*(-1/4) by ring] at a
  have e := mul_left_cancel₀ hn a
  unfold double single gb
  unfold single gb at e
  constructor <;> linarith

theorem pole (h : Matches bare s t u) (hk : s+t+u = 0) (hn : s*t*u ≠ 0) (L : ℝ) :
    Tendsto (fun ε => ε*regulated bare L ε) (𝓝[>] 0) (𝓝 (209/24)) :=
  (determine h hk hn).2 ▸ residue bare L

/-- A nonzero local residue excludes a finite regulator limit. -/
theorem finite_iff (bare L ct : ℝ) :
    (∃ y, Tendsto (fun ε => regulated bare L ε + ct/ε) (𝓝[>] 0) (𝓝 y)) ↔
      bare+single+double+ct = 0 := by
  constructor
  · rintro ⟨y,hy⟩
    have t := (tendsto_id.mono_left (nhdsWithin_le_nhds
      (a := (0:ℝ)) (s := Set.Ioi 0))).mul hy
    rw [zero_mul] at t
    refine tendsto_nhds_unique_of_eventuallyEq ((residue bare L).add_const ct) t ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    simp only [id_eq,mul_add,mul_div_cancel₀ _ (show 0 < ε from he).ne']
  · intro h
    refine ⟨_,(scale bare L).congr fun ε => ?_⟩
    have e : ct = -(bare+single+double) := by linarith
    simp only [regulated,numerator,mul_zero,exp_zero,mul_one,e,neg_div,sub_eq_add_neg]

end
end Theory.GravityPhase
