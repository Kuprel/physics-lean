import math.TraceState
import math.TracePower

/-!
# Interpolation between the operator norm and the norm of level 0

Let H be a bounded analytic function on the strip 0 ≤ Re z ≤ 1 with values in a C*-algebra with a trace. If
the operator norm of H is at most M₀ on the left edge and the L² norm of H is at most M₁ on the right edge,
then the norm of H(2/p) in L^p is at most M₀^(1-2/p) M₁^(2/p). This is a version of Stein's interpolation
theorem. Here p = 2^(n+1), so 2/p = 1/2^n.
-/

set_option autoImplicit false

namespace Theory.TraceStrip
open Complex NormedSpace Filter Topology Theory.TraceNorm Theory.TraceState Theory.TracePower
open Complex.HadamardThreeLines
open scoped ComplexConjugate
noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-- The function of the proof. Here k = H(1/P) and R = k*k + ε. -/
def phi (s : State A) (H : ℂ → A) (k : A) (ε : ℝ) (P : ℕ) (z : ℂ) : ℂ :=
  s.map (power (base k ε) (-(1/2) + P - P * z / 2) * star k * H z)

section
variable (s : State A) {H : ℂ → A} (k : A) {ε : ℝ} {P : ℕ}

theorem phi_diff (hd : DiffContOnCl ℂ H (verticalStrip 0 1)) :
    DiffContOnCl ℂ (phi s H k ε P) (verticalStrip 0 1) := by
  have a : Differentiable ℂ (fun z : ℂ => power (base k ε) (-(1/2) + P - P * z / 2) * star k) :=
    ((power_diff (base k ε)).comp (g := power (base k ε)) (by fun_prop)).mul_const _
  constructor
  · exact s.map.differentiable.comp_differentiableOn (a.differentiableOn.mul hd.1)
  · exact s.map.continuous.comp_continuousOn (a.continuous.continuousOn.mul hd.2)

theorem phi_bounded {K : ℝ} (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖H z‖ ≤ K) :
    BddAbove ((norm ∘ phi s H k ε P) '' verticalClosedStrip 0 1) := by
  refine ⟨‖s.map‖ * (Real.exp ((1/2 + P) * ‖CFC.log (base k ε)‖) * ‖star k‖ * K),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have r0 : 0 ≤ z.re ∧ z.re ≤ 1 := hz
  have re1 : (-(1/2) + P - P * z / 2 : ℂ).re = -(1/2) + P - P * z.re / 2 := by
    simp
  have p0 : (0:ℝ) ≤ P := P.cast_nonneg
  have b : ‖power (base k ε) (-(1/2) + P - P * z / 2)‖ ≤ Real.exp ((1/2 + P) * ‖CFC.log (base k ε)‖) := by
    refine (power_norm _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    rw [re1,abs_le]
    constructor <;> nlinarith only [r0.1,r0.2,p0,mul_le_mul_of_nonneg_left r0.2 p0,mul_nonneg p0 r0.1]
  refine (s.map.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_mul_le _ _).trans ?_
  refine mul_le_mul ((norm_mul_le _ _).trans ?_) (hb z hz) (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

/-- The left factor on both edges. -/
theorem factor_norm (hε : 0 < ε) (hP : 1 ≤ P) {w : ℂ} (hw : w.re = 0) :
    s.trace.norm 0 (k * power (base k ε) (((P:ℂ) - 1)/2 + w)) ≤ √(s.map (base k ε ^ P)).re := by
  have u : power (base k ε) w * star (power (base k ε) w) = 1 := by
    have h := power_unitary (base k ε) hw
    rwa [power_star,power_comm,← power_star] at h
  rw [power_add,← mul_assoc,s.trace.norm_right u]
  exact Real.le_sqrt_of_sq_le (edge_norm s hε hP)

theorem conj_half : conj (((P:ℂ) - 1)/2) = ((P:ℂ) - 1)/2 := by simp [conj_two]

theorem conj_line (y : ℝ) : conj (P * (y * I) / 2 : ℂ) = -(P * (y * I) / 2) := by
  simp [conj_two,neg_div]

theorem line_re (y : ℝ) : (P * (y * I) / 2 : ℂ).re = 0 := by simp

/-- The bound on the line Re z = 1. -/
theorem phi_right (hε : 0 < ε) (hP : 1 ≤ P) {M₁ : ℝ} (h₁ : ∀ y : ℝ, s.trace.norm 0 (H (1 + y * I)) ≤ M₁)
    (y : ℝ) : ‖phi s H k ε P (1 + y * I)‖ ≤ √(s.map (base k ε ^ P)).re * M₁ := by
  have e : power (base k ε) (-(1/2) + P - P * (1 + y * I) / 2) * star k =
      star (k * power (base k ε) (((P:ℂ) - 1)/2 + P * (y * I) / 2)) := by
    rw [star_mul,power_star,map_add,conj_half,conj_line y]
    congr 2
    ring
  unfold phi
  rw [e]
  refine (s.norm_map_le _ _).trans ?_
  exact mul_le_mul (factor_norm s k hε hP (line_re y)) (h₁ y) (s.trace.norm_nonneg _ _) (Real.sqrt_nonneg _)

/-- The bound on the line Re z = 0. -/
theorem phi_left (hε : 0 < ε) (hP : 1 ≤ P) {M₀ : ℝ} (h₀ : ∀ y : ℝ, ‖H (y * I)‖ ≤ M₀)
    (y : ℝ) : ‖phi s H k ε P (y * I)‖ ≤ (s.map (base k ε ^ P)).re * M₀ := by
  set κ := (s.map (base k ε ^ P)).re with hκ
  have κ0 : 0 ≤ κ := base_trace_nonneg s hε P
  have e : power (base k ε) (-(1/2) + P - P * (y * I) / 2) * star k * H (y * I) =
      star (power (base k ε) ((P:ℂ)/2)) *
        (star (k * power (base k ε) (((P:ℂ) - 1)/2 + P * (y * I) / 2)) * H (y * I)) := by
    have c : conj ((P:ℂ)/2) = (P:ℂ)/2 := by simp [conj_two]
    rw [star_mul,power_star,power_star,c,map_add,conj_half,conj_line y]
    have f : (-(1/2) + P - P * (y * I) / 2 : ℂ) = P/2 + ((P - 1)/2 + -(P * (y * I) / 2)) := by ring
    rw [f,power_add _ ((P:ℂ)/2)]
    simp only [mul_assoc]
  have a : s.trace.norm 0 (power (base k ε) ((P:ℂ)/2)) ≤ √κ :=
    Real.le_sqrt_of_sq_le (square_norm s hε P).le
  have b : s.trace.norm 0 (star (k * power (base k ε) (((P:ℂ) - 1)/2 + P * (y * I) / 2)) * H (y * I)) ≤
      √κ * M₀ := by
    refine (s.norm_mul_le_right 0 _ _).trans ?_
    rw [s.trace.norm_star]
    exact mul_le_mul (factor_norm s k hε hP (line_re y)) (h₀ y) (norm_nonneg _) (Real.sqrt_nonneg _)
  unfold phi
  rw [e]
  refine (s.norm_map_le _ _).trans ?_
  refine (mul_le_mul a b (s.trace.norm_nonneg _ _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc,Real.mul_self_sqrt κ0]

/-- The value at 1/P. -/
theorem phi_value (hε : 0 < ε) (hP : 1 ≤ P) (hk : H ((1/P : ℝ) : ℂ) = k) :
    phi s H k ε P ((1/P : ℝ) : ℂ) = s.map (base k ε ^ P) - ε * s.map (base k ε ^ (P-1)) := by
  have p0 : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hP)
  have e : (-(1/2) + P - P * ((1/P : ℝ) : ℂ) / 2 : ℂ) = ((P-1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hP,ofReal_div,ofReal_one,ofReal_natCast,mul_div_cancel₀ _ p0,Nat.cast_one]
    ring
  unfold phi
  rw [hk,e,power_nat hε,mul_assoc,base_split s k ε hP]

/-- The three lines theorem for a positive ε. -/
theorem strip_eps (hε : 0 < ε) (hP : 1 ≤ P) (hk : H ((1/P : ℝ) : ℂ) = k)
    (hd : DiffContOnCl ℂ H (verticalStrip 0 1)) {K : ℝ} (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖H z‖ ≤ K)
    {M₀ M₁ : ℝ} (h₀ : ∀ y : ℝ, ‖H (y * I)‖ ≤ M₀) (h₁ : ∀ y : ℝ, s.trace.norm 0 (H (1 + y * I)) ≤ M₁) :
    (s.map (base k ε ^ P)).re - ε * (s.map (base k ε ^ (P-1))).re ≤
      ((s.map (base k ε ^ P)).re * M₀) ^ (1 - 1/P : ℝ) * (√(s.map (base k ε ^ P)).re * M₁) ^ (1/P : ℝ) := by
  have p1 : (1:ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hz : ((1/P : ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ (((1/P : ℝ) : ℂ)).re ∧ (((1/P : ℝ) : ℂ)).re ≤ 1
    rw [ofReal_re]
    exact ⟨by positivity,(div_le_one₀ (by linarith only [p1])).mpr p1⟩
  have t := norm_le_interp_of_mem_verticalClosedStrip₀₁' (phi s H k ε P) hz (phi_diff s k hd)
    (phi_bounded s k hb) (a := (s.map (base k ε ^ P)).re * M₀) (b := √(s.map (base k ε ^ P)).re * M₁)
    (fun z h => by
      have e : z = z.im * I := by
        conv_lhs => rw [← re_add_im z,(h : z.re = 0),ofReal_zero,zero_add]
      rw [e]
      exact phi_left s k hε hP h₀ _)
    (fun z h => by
      have e : z = 1 + z.im * I := by
        conv_lhs => rw [← re_add_im z,(h : z.re = 1),ofReal_one]
      rw [e]
      exact phi_right s k hε hP h₁ _)
  rw [ofReal_re,phi_value s k hε hP hk] at t
  have q := (re_le_norm _).trans t
  rwa [sub_re,re_ofReal_mul] at q

/-- The limit ε → 0. -/
theorem strip_limit (hP : 1 ≤ P) (hk : H ((1/P : ℝ) : ℂ) = k)
    (hd : DiffContOnCl ℂ H (verticalStrip 0 1)) {K : ℝ} (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖H z‖ ≤ K)
    {M₀ M₁ : ℝ} (h₀ : ∀ y : ℝ, ‖H (y * I)‖ ≤ M₀) (h₁ : ∀ y : ℝ, s.trace.norm 0 (H (1 + y * I)) ≤ M₁) :
    (s.map ((star k * k) ^ P)).re ≤ ((s.map ((star k * k) ^ P)).re * M₀) ^ (1 - 1/P : ℝ) *
      (√(s.map ((star k * k) ^ P)).re * M₁) ^ (1/P : ℝ) := by
  have p1 : (1:ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have a : 0 ≤ (1/P : ℝ) := by positivity
  have b : 0 ≤ (1 - 1/P : ℝ) := sub_nonneg.mpr ((div_le_one₀ (by linarith only [p1])).mpr p1)
  have t1 := base_limit s k P
  have t2 := (tendsto_id (α := ℝ) (x := 𝓝 0)).mul (base_limit s k (P-1))
  have l := t1.sub t2
  simp only [id,zero_mul,sub_zero] at l
  have r := ((t1.mul_const M₀).rpow_const (Or.inr b)).mul ((t1.sqrt.mul_const M₁).rpow_const (Or.inr a))
  refine le_of_tendsto_of_tendsto (l.mono_left nhdsWithin_le_nhds) (r.mono_left nhdsWithin_le_nhds)
    (b := 𝓝[>] (0:ℝ)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact strip_eps s k hε hP hk hd hb h₀ h₁

end

/-- Division by the power of the norm. -/
theorem cancel {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) {P : ℕ} (hP : 1 ≤ P)
    (h : x^(2*P) ≤ (x^(2*P) * a) ^ (1 - 1/P : ℝ) * (√(x^(2*P)) * b) ^ (1/P : ℝ)) :
    x ≤ a ^ (1 - 1/P : ℝ) * b ^ (1/P : ℝ) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have p0 : (P:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hP)
  have e1 : √(x^(2*P)) = x^P := by rw [mul_comm,pow_mul,Real.sqrt_sq (pow_nonneg hx P)]
  have e2 : (x^P) ^ (1/P : ℝ) = x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx,mul_one_div_cancel p0,Real.rpow_one]
  have e3 : (x^(2*P)) ^ (1 - 1/P : ℝ) * x = x^(2*P-1) := by
    have c : ((2*P : ℕ) : ℝ) * (1 - 1/P) = ((2*P-2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
    rw [← Real.rpow_natCast,← Real.rpow_mul hx,c,Real.rpow_natCast,← pow_succ]
    congr 1
    omega
  have p : 0 < x^(2*P-1) := pow_pos h0 _
  rw [e1,Real.mul_rpow (pow_nonneg hx _) ha,Real.mul_rpow (pow_nonneg hx _) hb,e2] at h
  refine le_of_mul_le_mul_left ?_ p
  calc x^(2*P-1) * x = x^(2*P) := by rw [← pow_succ]; congr 1; omega
    _ ≤ _ := h
    _ = (x^(2*P)) ^ (1 - 1/P : ℝ) * x * (a ^ (1 - 1/P : ℝ) * b ^ (1/P : ℝ)) := by ring
    _ = _ := by rw [e3]

/-- **Interpolation.** Let H be a bounded analytic function on the strip 0 ≤ Re z ≤ 1, continuous on the
closed strip. If the operator norm of H is at most M₀ on the line Re z = 0 and the norm of level 0 of H is at
most M₁ on the line Re z = 1, then the norm of level n of H(1/2^n) is at most M₀^(1 - 1/2^n) M₁^(1/2^n). -/
theorem strip (s : State A) {H : ℂ → A} (hd : DiffContOnCl ℂ H (verticalStrip 0 1)) {K : ℝ}
    (hb : ∀ z ∈ verticalClosedStrip 0 1, ‖H z‖ ≤ K) {M₀ M₁ : ℝ} (h₀ : ∀ y : ℝ, ‖H (y * I)‖ ≤ M₀)
    (h₁ : ∀ y : ℝ, s.trace.norm 0 (H (1 + y * I)) ≤ M₁) (n : ℕ) :
    s.trace.norm n (H ((1/2^n : ℝ) : ℂ)) ≤ M₀ ^ (1 - 1/2^n : ℝ) * M₁ ^ (1/2^n : ℝ) := by
  have m0 : 0 ≤ M₀ := (norm_nonneg _).trans (h₀ 0)
  have m1 : 0 ≤ M₁ := (s.trace.norm_nonneg _ _).trans (h₁ 0)
  have c : (2^n : ℝ) = ((2^n : ℕ) : ℝ) := by push_cast; rfl
  have hP : 1 ≤ 2^n := Nat.one_le_two_pow
  rw [c]
  set k := H ((1/(2^n : ℕ) : ℝ) : ℂ) with hk
  have e : (s.map ((star k * k) ^ 2^n)).re = s.trace.norm n k ^ (2 * 2^n) := by
    rw [← pow_succ',s.trace.norm_pow,s.trace_map]
  have h := strip_limit s k hP hk.symm hd hb h₀ h₁
  rw [e] at h
  exact cancel (s.trace.norm_nonneg _ _) m0 m1 hP h

end
end Theory.TraceStrip
