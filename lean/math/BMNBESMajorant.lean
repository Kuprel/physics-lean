import math.BMNBESAdjacent
import math.BMNBESWeak
import math.BMNBetheSeries

/-!
# An absolutely summable bound for the full two-particle charge expansion
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology

/-- The pair (m,l) denotes the inverse powers j = m+1 and k = j+2l+1. -/
abbrev Pair := ℕ × ℕ

def lower (p : Pair) := p.1 + 1
def upper (p : Pair) := lower p + oddIndex p.2

def profile (x w : ℝ) (p : Pair) :=
  (-Bethe.ratio w)^p.1 * Bethe.ratio w^p.2 * ((lower p : ℝ)*upper p) *
    sinc ((lower p:ℝ)*x) * sinc ((upper p:ℝ)*x)

def envelope (b : ℝ) (n : ℕ) := ((n:ℝ)+1)^2*b^n

def major (b : ℝ) (p : Pair) := 2*(envelope b p.1 * envelope b p.2)

variable {b w x : ℝ}

theorem lower_pos (p : Pair) : 0 < lower p := Nat.succ_pos _

theorem upper_pos (p : Pair) : 0 < upper p := Nat.add_pos_left (lower_pos p) _

theorem envelope_nonneg (hb : 0 ≤ b) : 0 ≤ envelope b := by
  intro n
  change 0 ≤ ((n:ℝ)+1)^2*b^n
  positivity

theorem envelope_sum (hb : 0 ≤ b) (h : b < 1) : Summable (envelope b) := by
  have hn : ‖b‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hb]
  have t := ((summable_pow_mul_geometric_of_norm_lt_one 2 hn).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left 2)).add
      (summable_geometric_of_lt_one hb h)
  refine t.congr fun n => ?_
  simp only [envelope]
  ring

theorem major_sum (hb : 0 ≤ b) (h : b < 1) : Summable (major b) := by
  have t := envelope_sum hb h
  exact (t.mul_of_nonneg t (envelope_nonneg hb) (envelope_nonneg hb)).mul_left 2

theorem major_nonneg (hb : 0 ≤ b) (p : Pair) : 0 ≤ major b p :=
  mul_nonneg (by norm_num) (mul_nonneg (envelope_nonneg hb _) (envelope_nonneg hb _))

theorem profile_bound (h : |Bethe.ratio w| ≤ b) (p : Pair) :
    |profile x w p| ≤ major b p := by
  have hb := (abs_nonneg _).trans h
  have c : (lower p:ℝ)*upper p ≤ 2*((p.1:ℝ)+1)^2*((p.2:ℝ)+1)^2 := by
    unfold upper lower oddIndex
    push_cast
    calc
      _ ≤ ((p.1:ℝ)+1) * (2*((p.1:ℝ)+1)*((p.2:ℝ)+1)) := by
        gcongr
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.1) (Nat.cast_nonneg p.2)]
      _ ≤ ((p.1:ℝ)+1) * (2*((p.1:ℝ)+1)*((p.2:ℝ)+1)) * ((p.2:ℝ)+1) :=
        le_mul_of_one_le_right (by positivity) (by simp)
      _ = _ := by ring
  rw [profile,abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (lower p:ℝ)*upper p)]
  calc
    _ ≤ b^p.1*b^p.2*(2*((p.1:ℝ)+1)^2*((p.2:ℝ)+1)^2)*1*1 := by
      gcongr <;> exact abs_sinc_le_one _
    _ = _ := by unfold major envelope; ring

theorem ratio_limit {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 w)) (hw : 0 < w) :
    Tendsto (fun i => Bethe.ratio (f i)) l (𝓝 (Bethe.ratio w)) :=
  (hf.sub_const _).div (hf.add_const _) (by positivity)

theorem profile_limit {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 w)) (hw : 0 < w) (p : Pair) :
    Tendsto (fun i => profile (f i) (g i) p) l (𝓝 (profile x w p)) := by
  have t := ratio_limit hg hw
  exact ((((t.neg.pow _).mul (t.pow _)).mul_const _).mul
    (continuous_sinc.continuousAt.tendsto.comp (hf.const_mul _))).mul
      (continuous_sinc.continuousAt.tendsto.comp (hf.const_mul _))

end
end Theory.PlaneWave.BES
