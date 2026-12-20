import math.EventAxisStream

/-!
# A radial integral without a numerical angle calibration

The positions are the aligned position, one rotation away and
two equal rotations away. There is a sequence of such triples
approaching alignment. A first difference and a second difference
of the recorded phases determine the optical depth integral.
Only equality of the two angular steps enters the decoder.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Filter Topology Orbital Optics

structure Runs where
  start : Pairs
  once : ℕ → Pairs
  twice : ℕ → Pairs

namespace Runs
variable (V : Runs)

def first (n : ℕ) := offset (V.once n) V.start
def second (n : ℕ) := 2*V.first n - offset (V.twice n) V.start
def integral := limUnder atTop (fun n => V.first n ^ 2 / V.second n) /
  (fraction V.start*(1-fraction V.start))

end Runs

structure Sweep (V : Runs) {G : Exterior} (U : Factor G) (F : Flash G) where
  step : ℕ → ℝ
  small : Tendsto step atTop (𝓝 0)
  pos : ∀ n, 0 < step n
  zero : Recorded V.start U F 0
  one : ∀ n, Recorded (V.once n) U F (step n)
  two : ∀ n, Recorded (V.twice n) U F (2*step n)

namespace Sweep
variable {V : Runs} {G : Exterior} {U : Factor G} {F : Flash G} (h : Sweep V U F)

theorem from_right : Tendsto h.step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.small,Eventually.of_forall h.pos⟩

theorem doubled : Tendsto (fun n => 2*h.step n) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa only [mul_zero] using h.small.const_mul 2,
    Eventually.of_forall fun n => mul_pos (by norm_num) (h.pos n)⟩

theorem first_order :
    Tendsto (fun n => V.first n/h.step n) atTop (𝓝 (rate F)) := by
  have v := ((U.delay_limit F).comp h.from_right).mul h.small
  rw [mul_zero] at v
  have k := tendsto_const_nhds (x:=rate F) |>.sub (v.const_mul F.ω)
  rw [mul_zero,sub_zero] at k
  apply k.congr'
  filter_upwards with n
  have p := h.pos n
  rw [Runs.first,(h.one n).difference h.zero p,Function.comp_apply]
  field_simp

theorem second_order :
    Tendsto (fun n => V.second n / h.step n ^ 2) atTop
      (𝓝 (F.ω/U.depth F.s F.o)) := by
  have a := (U.delay_limit F).comp h.from_right
  have b := (U.delay_limit F).comp h.doubled
  have l := ((b.const_mul 4).sub (a.const_mul 2)).const_mul F.ω
  rw [show F.ω*(4*(1/(2*U.depth F.s F.o))-2*(1/(2*U.depth F.s F.o))) =
     F.ω/U.depth F.s F.o by ring] at l
  apply l.congr'
  filter_upwards with i
  have p := h.pos i
  rw [Runs.second,Runs.first,(h.one i).difference h.zero p,
    (h.two i).difference h.zero (mul_pos (by norm_num) p),Function.comp_apply,Function.comp_apply]
  field_simp
  ring

include h in
theorem measured : V.integral = U.depth F.s F.o / √(G.A G.p) := by
  have z := U.depth_pos F
  have w := F.omega_pos
  have p := sqrt_pos.mpr (G.rising _ G.hp.le)
  have l : Tendsto (fun n => V.first n ^ 2 / V.second n) atTop
      (𝓝 (rate F ^ 2 / (F.ω/U.depth F.s F.o))) := by
    apply ((h.first_order.pow 2).div h.second_order (div_pos w z).ne').congr'
    filter_upwards with n
    change (V.first n / h.step n)^2 / (V.second n / h.step n^2) = _
    rw [div_pow,div_div_div_cancel_right₀ (pow_ne_zero 2 (h.pos n).ne')]
  rw [Runs.integral,l.limUnder_eq,h.zero.ratio,rate,
    show 1-F.ω/(√(G.A G.p)+F.ω) = √(G.A G.p)/(√(G.A G.p)+F.ω) by field_simp; ring]
  field_simp

end Sweep
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
