import math.ReflectionGap

/-!
# A positive time step

Let T be a positive operator of norm at most 1 on a complex Hilbert space, with T w = w for
a unit vector w, the vacuum. Then T = S² with S positive, so there is half a time step, and
⟨ψ, Tⁿ ψ⟩ = ‖Sⁿ ψ‖². It follows that

* the correlations ⟨ψ, Tⁿ ψ⟩ are nonnegative, decrease with n and are log-convex;
* a gap is seen after a single step: ‖T ψ‖ ≤ q ‖ψ‖ for all ψ orthogonal to w if and only if
  ⟨ψ, T ψ⟩ ≤ q ‖ψ‖² for these ψ;
* the spectrum of T lies in [0,1];
* there are powers T^s for all real s > 0, a semigroup which fixes w and has the same
  gap: ‖T^s ψ‖ ≤ q^s ‖ψ‖ (`flow`).

Self-adjointness is not enough. All four fail when T is -1/2 on the vectors orthogonal to w.
-/

set_option autoImplicit false

namespace Theory.PositiveStep
open Filter Topology
open scoped InnerProductSpace NNReal
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-! ## Half a step -/

/-- A positive operator is the square of a positive operator. -/
theorem half (p : T.IsPositive) :
    ∃ S : H →L[ℂ] H, S.IsPositive ∧ S * S = T ∧ ‖S‖^2 = ‖T‖ := by
  have n : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr p
  refine ⟨CFC.sqrt T,ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T),
    CFC.sqrt_mul_sqrt_self T n,?_⟩
  rw [CFC.norm_sqrt T n,Real.sq_sqrt (norm_nonneg T)]

omit [CompleteSpace H] in
/-- Half a step fixes every vector which a full step fixes. -/
theorem half_fixed {S : H →L[ℂ] H} (s : S.IsPositive) (e : S * S = T) {w : H} (fix : T w = w) :
    S w = w := by
  let φ := S w - w
  have a : S φ = -φ := by
    have b : S (S w) = w := by rw [← mul_apply_eq_comp,e,fix]
    simp only [φ,map_sub,b,neg_sub]
  have b := s.re_inner_nonneg_right φ
  rw [a,inner_neg_right,map_neg,inner_self_eq_norm_sq] at b
  have c : ‖φ‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (by linarith only [b]) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp c)

omit [CompleteSpace H] in
theorem power_half {S : H →L[ℂ] H} (s : S.IsPositive) (e : S * S = T) (ψ : H) (n : ℕ) :
    ⟪ψ,(T^n) ψ⟫_ℂ = ((‖(S^n) ψ‖^2 : ℝ) : ℂ) := by
  have d := ReflectionGap.power_double S (fun x y => s.inner_left_eq_inner_right x y) n ψ
  rw [← e,← pow_two,← pow_mul,← d,inner_self_eq_norm_sq_to_K]
  norm_cast

/-! ## Correlations -/

/-- The correlations of a state with its later copies are real and nonnegative. -/
theorem real (p : T.IsPositive) (ψ : H) (n : ℕ) :
    0 ≤ (⟪ψ,(T^n) ψ⟫_ℂ).re ∧ (⟪ψ,(T^n) ψ⟫_ℂ).im = 0 := by
  obtain ⟨S,s,e,_⟩ := half p
  rw [power_half s e]
  exact ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _,Complex.ofReal_im _⟩

/-- They decrease with time. -/
theorem decreasing (p : T.IsPositive) (c : ‖T‖ ≤ 1) (ψ : H) :
    Antitone fun n : ℕ => (⟪ψ,(T^n) ψ⟫_ℂ).re := by
  obtain ⟨S,s,e,m⟩ := half p
  have b : ‖S‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg S)).mp (m.trans_le c)
  refine antitone_nat_of_succ_le fun n => ?_
  rw [power_half s e,power_half s e,Complex.ofReal_re,Complex.ofReal_re,pow_succ' S n,
    mul_apply_eq_comp]
  refine pow_le_pow_left₀ (norm_nonneg _) ((S.le_opNorm _).trans ?_) 2
  exact mul_le_of_le_one_left (norm_nonneg _) b

/-- They are log-convex. So the ratio of two successive correlations never decreases. -/
theorem convex (p : T.IsPositive) (ψ : H) (n : ℕ) :
    (⟪ψ,(T^(n+1)) ψ⟫_ℂ).re^2 ≤ (⟪ψ,(T^n) ψ⟫_ℂ).re * (⟪ψ,(T^(n+2)) ψ⟫_ℂ).re := by
  obtain ⟨S,s,e,_⟩ := half p
  simp only [power_half s e,Complex.ofReal_re]
  have a : ‖(S^(n+1)) ψ‖^2 ≤ ‖(S^n) ψ‖ * ‖(S^(n+2)) ψ‖ := by
    have b : ⟪(S^(n+1)) ψ,(S^(n+1)) ψ⟫_ℂ = ⟪(S^n) ψ,(S^(n+2)) ψ⟫_ℂ := by
      rw [pow_succ' S n,mul_apply_eq_comp,s.inner_left_eq_inner_right,← mul_apply_eq_comp,
        ← mul_apply_eq_comp,← pow_two,← pow_add,add_comm 2 n]
    have d := norm_inner_le_norm (𝕜 := ℂ) ((S^n) ψ) ((S^(n+2)) ψ)
    rw [← b,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at d
    exact d
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) a 2

/-! ## The gap after one step -/

omit [CompleteSpace H] in
theorem orth (p : T.IsPositive) {w ψ : H} (fix : T w = w) (o : ⟪w,ψ⟫_ℂ = 0) :
    ⟪w,T ψ⟫_ℂ = 0 := by rw [← p.inner_left_eq_inner_right,fix,o]

/-- With a gap every correlation loses at least the factor q in each step. -/
theorem rate (p : T.IsPositive) {w : H} (fix : T w = w) {q : ℝ}
    (g : ∀ ψ, ⟪w,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) {ψ : H} (o : ⟪w,ψ⟫_ℂ = 0) (n : ℕ) :
    (⟪ψ,(T^(n+1)) ψ⟫_ℂ).re ≤ q * (⟪ψ,(T^n) ψ⟫_ℂ).re := by
  obtain ⟨S,s,e,_⟩ := half p
  have f := half_fixed s e fix
  have on : ⟪w,(S^n) ψ⟫_ℂ = 0 := by
    induction n with
    | zero => exact o
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact orth s f ih
  rw [power_half s e,power_half s e,Complex.ofReal_re,Complex.ofReal_re]
  let φ := (S^n) ψ
  have a : ⟪(S^(n+1)) ψ,(S^(n+1)) ψ⟫_ℂ = ⟪φ,T φ⟫_ℂ := by
    rw [pow_succ',mul_apply_eq_comp,s.inner_left_eq_inner_right,← mul_apply_eq_comp,e]
  have b := norm_inner_le_norm (𝕜 := ℂ) φ (T φ)
  rw [← a,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at b
  refine b.trans ((mul_le_mul_of_nonneg_left (g φ on) (norm_nonneg _)).trans_eq ?_)
  ring

/-- Two values of the quadratic form ⟨ψ, T ψ⟩ bound the norm of T ψ. This is the
Cauchy–Schwarz inequality of the form, at ψ and T ψ. -/
theorem one_step (p : T.IsPositive) {q : ℝ} (hq : 0 ≤ q) {ψ : H}
    (a : (⟪ψ,T ψ⟫_ℂ).re ≤ q * ‖ψ‖^2) (b : (⟪T ψ,T (T ψ)⟫_ℂ).re ≤ q * ‖T ψ‖^2) :
    ‖T ψ‖ ≤ q * ‖ψ‖ := by
  obtain ⟨S,s,e,_⟩ := half p
  have form (φ : H) : (⟪φ,T φ⟫_ℂ).re = ‖S φ‖^2 := by
    have a := power_half s e φ 1
    rw [pow_one,pow_one] at a
    rw [a,Complex.ofReal_re]
  rw [form] at a b
  have c : ‖T ψ‖^2 ≤ ‖S ψ‖ * ‖S (T ψ)‖ := by
    have d : ⟪T ψ,T ψ⟫_ℂ = ⟪S ψ,S (T ψ)⟫_ℂ := by
      rw [← s.inner_left_eq_inner_right,← mul_apply_eq_comp,e]
    have g := norm_inner_le_norm (𝕜 := ℂ) (S ψ) (S (T ψ))
    rw [← d,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at g
    exact g
  rcases (norm_nonneg (T ψ)).eq_or_lt with z|z
  · rw [← z]
    exact mul_nonneg hq (norm_nonneg _)
  have d : ‖T ψ‖^2 * ‖T ψ‖^2 ≤ (q*‖ψ‖)^2 * ‖T ψ‖^2 := by
    calc _ = (‖T ψ‖^2)^2 := by ring
      _ ≤ (‖S ψ‖ * ‖S (T ψ)‖)^2 := pow_le_pow_left₀ (sq_nonneg _) c 2
      _ = ‖S ψ‖^2 * ‖S (T ψ)‖^2 := mul_pow _ _ _
      _ ≤ (q*‖ψ‖^2) * (q*‖T ψ‖^2) := mul_le_mul a b (sq_nonneg _) (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hq (norm_nonneg _)) two_ne_zero).mp
    (le_of_mul_le_mul_right d (by positivity))

/-- **For a positive step the gap is the bottom of a quadratic form.** One step suffices. -/
theorem gap_iff (p : T.IsPositive) {w : H} (fix : T w = w) {q : ℝ} (hq : 0 ≤ q) :
    (∀ ψ, ⟪w,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ ψ, ⟪w,ψ⟫_ℂ = 0 → (⟪ψ,T ψ⟫_ℂ).re ≤ q * ‖ψ‖^2 := by
  constructor
  · intro g ψ o
    have a := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) ψ (T ψ))
    refine a.trans ((mul_le_mul_of_nonneg_left (g ψ o) (norm_nonneg _)).trans_eq ?_)
    ring
  exact fun g ψ o => one_step p hq (g ψ o) (g (T ψ) (orth p fix o))

/-! ## Spectrum -/

/-- The spectrum of a positive contraction lies in the unit interval. -/
theorem spectrum_unit (p : T.IsPositive) (c : ‖T‖ ≤ 1) :
    spectrum ℂ T ⊆ Complex.ofReal '' Set.Icc 0 1 := by
  intro z hz
  have r : z = (z.re : ℂ) := p.isSelfAdjoint.mem_spectrum_eq_re hz
  have m : z.re ∈ spectrum ℝ T := by
    rw [r] at hz
    exact (spectrum.algebraMap_mem_iff ℂ).mp hz
  have a : 0 ≤ z.re := SpectrumRestricts.nnreal_iff.mp p.spectrumRestricts _ m
  have b : ‖z‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (H →L[ℂ] H) with s|s
    · rw [spectrum.of_subsingleton] at hz
      exact hz.elim
    exact (spectrum.norm_le_norm_of_mem hz).trans c
  exact ⟨z.re,⟨a,(Complex.re_le_norm z).trans b⟩,r.symm⟩

/-! ## Real powers -/

/-- The power T^s for real s > 0, by functional calculus. -/
def flow (T : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H := CFC.nnrpow T s.toNNReal

theorem flow_positive (T : H →L[ℂ] H) (s : ℝ) : (flow T s).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.nnrpow_nonneg

theorem flow_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    flow T (s+t) = flow T s * flow T t := by
  unfold flow
  rw [Real.toNNReal_add hs.le ht.le]
  exact CFC.nnrpow_add (Real.toNNReal_pos.mpr hs) (Real.toNNReal_pos.mpr ht)

theorem flow_one (p : T.IsPositive) : flow T 1 = T := by
  unfold flow
  rw [Real.toNNReal_one]
  exact CFC.nnrpow_one T (ContinuousLinearMap.nonneg_iff_isPositive.mpr p)

/-- At integer times these are the powers of T. -/
theorem flow_nat (p : T.IsPositive) {n : ℕ} (hn : 0 < n) : flow T n = T^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with z|z
    · subst z
      rw [zero_add,Nat.cast_one,flow_one p,pow_one]
    rw [Nat.cast_succ,flow_add (Nat.cast_pos.mpr z) one_pos,ih z,flow_one p,pow_succ]

theorem flow_norm (p : T.IsPositive) (c : ‖T‖ ≤ 1) {s : ℝ} (hs : 0 < s) : ‖flow T s‖ ≤ 1 := by
  have a := CFC.norm_nnrpow T (Real.toNNReal_pos.mpr hs)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr p)
  exact a.trans_le (Real.rpow_le_one (norm_nonneg _) c (NNReal.coe_nonneg _))

theorem flow_double {s : ℝ} (hs : 0 < s) (ψ : H) :
    ⟪ψ,flow T (s+s) ψ⟫_ℂ = ((‖flow T s ψ‖^2 : ℝ) : ℂ) := by
  rw [flow_add hs hs,mul_apply_eq_comp,← (flow_positive T s).inner_left_eq_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The vacuum does not move at any time. -/
theorem flow_fixed (p : T.IsPositive) (c : ‖T‖ ≤ 1) {w : H} (unit : ‖w‖ = 1) (fix : T w = w)
    {s : ℝ} (hs : 0 < s) : flow T s w = w := by
  have one {t : ℝ} (ht : 0 < t) : ‖flow T t w‖ = 1 := by
    refine le_antisymm (((flow T t).le_opNorm w).trans ?_) ?_
    · rw [unit,mul_one]
      exact flow_norm p c ht
    obtain ⟨n,hn⟩ := exists_nat_gt t
    have a : (T^n) w = w := by
      clear hn
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ,mul_apply_eq_comp,fix,ih]
    have b : T^n = flow T (n - t) * flow T t := by
      rw [← flow_add (sub_pos.mpr hn) ht,sub_add_cancel]
      exact (flow_nat p (Nat.cast_pos.mp (ht.trans hn))).symm
    rw [b,mul_apply_eq_comp] at a
    have d := (flow T (n - t)).le_opNorm (flow T t w)
    rw [a,unit] at d
    exact d.trans (mul_le_of_le_one_left (norm_nonneg _) (flow_norm p c (sub_pos.mpr hn)))
  have a := flow_double (T := T) (half_pos hs) w
  rw [add_halves,one (half_pos hs),one_pow,Complex.ofReal_one] at a
  exact ((inner_eq_one_iff_of_norm_eq_one unit (one hs)).mp a).symm

/-- **The gap at real times.** If one step multiplies the norm by at most q away from the
vacuum, then time s multiplies it by at most q^s. -/
theorem flow_gap (p : T.IsPositive) (c : ‖T‖ ≤ 1) {w : H} (fix : T w = w) {q : ℝ} (hq : 0 ≤ q)
    (g : ∀ ψ, ⟪w,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) {s : ℝ} (hs : 0 < s) {ψ : H}
    (o : ⟪w,ψ⟫_ℂ = 0) : ‖flow T s ψ‖ ≤ q^s * ‖ψ‖ := by
  have small {t : ℝ} (ht : 0 < t) : ‖flow T t ψ‖ ≤ ‖ψ‖ :=
    ((flow T t).le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg _) (flow_norm p c ht))
  -- the bound for a rate r with 0 < r ≤ 1
  have main {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (k : ∀ ψ, ⟪w,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ r * ‖ψ‖) :
      ‖flow T s ψ‖ ≤ r^s * ‖ψ‖ := by
    have steps (n : ℕ) : ⟪w,(T^n) ψ⟫_ℂ = 0 ∧ ‖(T^n) ψ‖ ≤ r^n * ‖ψ‖ := by
      induction n with
      | zero => exact ⟨o,by simp⟩
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp]
        refine ⟨orth p fix ih.1,(k _ ih.1).trans ?_⟩
        rw [pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.2 h0.le
    have rough {t : ℝ} (ht : 0 < t) : ‖flow T t ψ‖ ≤ r^(t-1) * ‖ψ‖ := by
      rcases lt_or_ge t 1 with l|l
      · refine (small ht).trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by linarith only [l])
      have n0 : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr l
      have le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht.le
      have f : ‖flow T t ψ‖ ≤ ‖(T^⌊t⌋₊) ψ‖ := by
        rcases le.eq_or_lt with z|z
        · rw [← flow_nat p n0,z]
        have a : flow T t = flow T (t - ⌊t⌋₊) * T^⌊t⌋₊ := by
          rw [← flow_nat p n0,← flow_add (sub_pos.mpr z) (Nat.cast_pos.mpr n0),sub_add_cancel]
        rw [a,mul_apply_eq_comp]
        exact ((flow T _).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (flow_norm p c (sub_pos.mpr z)))
      refine f.trans ((steps _).2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith only [Nat.lt_floor_add_one t])
    let f (n : ℕ) : ℝ := if n = 0 then 0 else ‖flow T (n*s) ψ‖ / r^(n*s)
    have dbl (n : ℕ) : f n ^ 2 ≤ ‖ψ‖ * f (2*n) := by
      rcases Nat.eq_zero_or_pos n with z|z
      · subst z
        simp [f]
      have hn : 0 < (n:ℝ)*s := mul_pos (Nat.cast_pos.mpr z) hs
      simp only [f,ite_eq_right z.ne',ite_eq_right (show 2*n ≠ 0 by omega)]
      have e : ((2*n : ℕ) : ℝ)*s = n*s + n*s := by push_cast; ring
      have a : ‖flow T (n*s) ψ‖^2 ≤ ‖ψ‖ * ‖flow T (n*s + n*s) ψ‖ := by
        have b := norm_inner_le_norm (𝕜 := ℂ) ψ (flow T (n*s + n*s) ψ)
        rw [flow_double hn,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at b
        exact b
      rw [e,div_pow,Real.rpow_add h0,← pow_two,← mul_div_assoc]
      exact div_le_div_of_nonneg_right a (by positivity)
    have bdd (n : ℕ) : f n ≤ ‖ψ‖ / r := by
      rcases Nat.eq_zero_or_pos n with z|z
      · subst z
        simp only [f,ite_true]
        positivity
      have hn : 0 < (n:ℝ)*s := mul_pos (Nat.cast_pos.mpr z) hs
      simp only [f,ite_eq_right z.ne']
      rw [div_le_iff₀ (Real.rpow_pos_of_pos h0 _)]
      refine (rough hn).trans_eq ?_
      rw [Real.rpow_sub h0,Real.rpow_one]
      ring
    have t := ReflectionGap.doubling (norm_nonneg ψ) dbl bdd 1
    simp only [f,ite_eq_right one_ne_zero,Nat.cast_one,one_mul] at t
    rw [div_le_iff₀ (Real.rpow_pos_of_pos h0 _)] at t
    rwa [mul_comm] at t
  rcases le_or_gt q 1 with h1|h1
  · rcases hq.eq_or_lt with z|z
    · -- q = 0 is a limit of positive rates
      subst z
      have lim : Tendsto (fun r : ℝ => r^s * ‖ψ‖) (𝓝[>] 0) (𝓝 ((0:ℝ)^s * ‖ψ‖)) :=
        (((Real.continuous_rpow_const hs.le).tendsto 0).mul_const _).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
      refine main hr.1 hr.2 fun φ u => (g φ u).trans ?_
      rw [zero_mul]
      exact mul_nonneg hr.1.le (norm_nonneg _)
    exact main z h1 g
  exact (small hs).trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow h1.le hs.le))

end
end Theory.PositiveStep
