import math.WilsonDualBound

/-!
# A walk with an unbounded current

A current m is decomposed by its size: the piece number s is at most 2^s δ, and for s ≥ 1 it
vanishes where |m| ≤ 2^(s-1) δ (`shell`). Each piece is again a current with the same transport.
If δ bounds the norm of m in L^(4q), then the mean squares of the pieces decrease fast
(`piece_square`). Together with the moments of the walks with bounded currents this gives the norm
of the walk in L^q: it is at most C q √T δ (`walk_bound`). The constant depends only on the
dimension.
-/

set_option autoImplicit false

namespace Theory.WilsonLevels
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonField Theory.WilsonCarrier Theory.WilsonBinary
open Theory.WilsonDual Theory.WilsonSize
open scoped InnerProductSpace
noncomputable section

/-! ## The levels -/

/-- The factor which cuts a vector of the length r at the length l. -/
def cut (l r : ℝ) : ℝ := l / max l r

theorem cut_cont {l : ℝ} (hl : 0 < l) : Continuous (cut l) :=
  continuous_const.div (continuous_const.max continuous_id) fun _ =>
    (hl.trans_le (le_max_left _ _)).ne'

theorem cut_mul {l : ℝ} (hl : 0 < l) (r : ℝ) : cut l r * r = min l r := by
  have p : 0 < max l r := hl.trans_le (le_max_left _ _)
  rw [cut,div_mul_eq_mul_div,div_eq_iff p.ne',mul_comm (min l r),max_mul_min]

theorem cut_one {l r : ℝ} (hl : 0 < l) (h : r ≤ l) : cut l r = 1 := by
  rw [cut,max_eq_left h,div_self hl.ne']

/-- The factor of the piece number s. -/
def shell (δ : ℝ) : ℕ → ℝ → ℝ
  | 0, r => cut δ r
  | s+1, r => cut (2^(s+1) * δ) r - cut (2^s * δ) r

section
variable {δ : ℝ} (hδ : 0 < δ)
include hδ

theorem shell_cont (s : ℕ) : Continuous (shell δ s) := by
  cases s with
  | zero => exact cut_cont hδ
  | succ s => exact (cut_cont (by positivity)).sub (cut_cont (by positivity))

theorem shell_sum (n : ℕ) {r : ℝ} (h : r ≤ 2^n * δ) : ∑ s ∈ range (n+1), shell δ s r = 1 := by
  rw [sum_range_succ']
  simp only [shell]
  rw [sum_range_sub (fun s => cut (2^s * δ) r),pow_zero,one_mul,sub_add_cancel]
  exact cut_one (by positivity) h

theorem shell_le (s : ℕ) {r : ℝ} (r0 : 0 ≤ r) : |shell δ s r * r| ≤ 2^s * δ := by
  cases s with
  | zero =>
    rw [shell,cut_mul hδ,abs_of_nonneg (le_min hδ.le r0),pow_zero,one_mul]
    exact min_le_left _ _
  | succ s =>
    have p : 0 < 2^s * δ := by positivity
    rw [shell,sub_mul,cut_mul (by positivity),cut_mul p,pow_succ]
    have a := le_min p.le r0
    have b : 0 ≤ min (2^s * 2 * δ) r := le_min (by positivity) r0
    have c := min_le_left (2^s * 2 * δ) r
    have d := min_le_left (2^s * δ) r
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d,p]

/-- The piece number s+1 vanishes below the level s. -/
theorem shell_zero (s : ℕ) {r : ℝ} (h : r ≤ 2^s * δ) : shell δ (s+1) r = 0 := by
  have p : 0 < 2^s * δ := by positivity
  rw [shell,cut_one p h,cut_one (by positivity) (h.trans _),sub_self]
  rw [pow_succ]
  linarith only [p]

end

/-- The constant of a space of dimension d. -/
def rate (d : ℕ) : ℝ := 4 * (4^d * Real.exp 13)

theorem rate_large (d : ℕ) : 4 ≤ rate d :=
  le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (Real.one_le_exp (by norm_num)))

/-! ## The pieces of a current -/

section
variable [Extra] {G E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : Axis} {A : (Cell → G) → E ≃ₗᵢ[ℝ] E}

theorem walk_sum {ι : Type} (s : Finset ι) (m : ι → (Cell → G) → E) (T : ℕ) (x : Cell → G) :
    walk a A (fun x => ∑ i ∈ s, m i x) T x = ∑ i ∈ s, walk a A (m i) T x := by
  induction T generalizing x with
  | zero => simp only [walk,sum_const_zero]
  | succ T ih => simp only [walk,ih,map_sum,sum_add_distrib]

/-- The pieces are again currents with the same transport. -/
theorem _root_.Theory.WilsonCarrier.Cocycle.scale [Group G] [TopologicalSpace G]
    {m : (Cell → G) → E} (c : Cocycle a A m) {w : ℝ → ℝ} (cw : Continuous w) :
    Cocycle a A fun x => w ‖m x‖ • m x where
  contA := c.contA
  contm := (cw.comp c.contm.norm).smul c.contm
  slabA := c.slabA
  slabm := needs_map c.slabm fun v => w ‖v‖ • v
  turnA := c.turnA
  turnm x := by rw [c.turnm,norm_neg,LinearIsometryEquiv.norm_map,smul_neg,map_smul]

end

section
variable [Extra] {G N E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {a : Axis} {A : (Cell → G) → E ≃ₗᵢ[ℝ] E} {m : (Cell → G) → E} {δ : ℝ}

omit [IsTopologicalGroup G] [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  [MeasurableSpace E] [BorelSpace E] in
/-- The mean square of a piece. -/
theorem piece_square (h : Limit R ν β P) (c : Cocycle a A m) (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q)
    (small : Small P (4*q) m δ) (s : ℕ) :
    Small P 2 (fun x => shell δ s ‖m x‖ • m x) (2^s * δ * (4/4^s)^q) := by
  have := h.prob
  have cm := c.contm
  have cp : Continuous fun x => shell δ s ‖m x‖ • m x := (c.scale (shell_cont hδ s)).contm
  have size (x : Cell → G) : ‖shell δ s ‖m x‖ • m x‖ = |shell δ s ‖m x‖ * ‖m x‖| := by
    rw [norm_smul,abs_mul,abs_norm,Real.norm_eq_abs]
  cases s with
  | zero =>
    refine (Small.bounded hδ.le (cont_int P cp).aestronglyMeasurable fun x => ?_).mono ?_
    · rw [size]
      simpa using shell_le hδ 0 (norm_nonneg (m x))
    · rw [pow_zero,pow_zero,one_mul,div_one]
      exact le_mul_of_one_le_right hδ.le (one_le_pow₀ (by norm_num))
  | succ s =>
    obtain ⟨_,_,_,b⟩ := (Small.iff_integral (by omega)).mp small
    have p : 0 < 2^s * δ := by positivity
    refine (Small.iff_integral (by norm_num)).mpr ⟨by positivity,
      (cont_int P cp).aestronglyMeasurable,cont_int P (cp.norm.pow 2),?_⟩
    have point (x : Cell → G) : ‖shell δ (s+1) ‖m x‖ • m x‖^2 ≤
        ((2^(s+1) * δ)^2 / (2^s * δ)^(4*q)) * ‖m x‖^(4*q) := by
      rcases le_or_gt ‖m x‖ (2^s * δ) with l | l
      · rw [shell_zero hδ s l,zero_smul,norm_zero,zero_pow two_ne_zero]
        positivity
      rw [size]
      have k := pow_le_pow_left₀ (abs_nonneg _) (shell_le hδ (s+1) (norm_nonneg (m x))) 2
      refine k.trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le l.le _) (by positivity)
    calc _ ≤ ∫ x, ((2^(s+1) * δ)^2 / (2^s * δ)^(4*q)) * ‖m x‖^(4*q) ∂P :=
          integral_mono (cont_int P (cp.norm.pow 2)) (cont_int P (by fun_prop)) point
      _ ≤ ((2^(s+1) * δ)^2 / (2^s * δ)^(4*q)) * δ^(4*q) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left b (by positivity)
      _ = (2^(s+1) * δ * (4/4^(s+1))^q)^2 := by
          have e : (4:ℝ)/4^(s+1) = 1/(2^s)^2 := by
            rw [← pow_mul,mul_comm s 2,pow_mul,pow_succ]
            norm_num
            field_simp
          rw [e,mul_pow _ δ (4*q),div_pow,one_pow,← pow_mul,← pow_mul]
          field_simp
          ring

open Module in
/-- **The norm of a walk from the mean square of a bounded current.** -/
theorem level_bound (h : Limit R ν β P) (c : Cocycle a A m) {L κ : ℝ} (L0 : 0 < L)
    (hL : ∀ x, ‖m x‖ ≤ L) {q : ℕ} (hq : 2 ≤ q) (κ0 : 0 ≤ κ) (small : Small P 2 m (L * κ^q))
    (T : ℕ) : Small P q (walk a A m T) (2 * rate (finrank ℝ E) * q * √T * L * κ) := by
  have := h.prob
  obtain ⟨n,rfl⟩ : ∃ n, q = n+2 := ⟨q-2,by omega⟩
  have cw : Continuous (walk a A m T) := c.walk_cont T
  have K4 := rate_large (finrank ℝ E)
  have s2 := walk_square h c small T
  have s3 := moment_bound h c L0 hL (p := 2*(n+1)) (by omega) T
  change Small P _ _ (rate (finrank ℝ E) * _ * _ * _) at s3
  generalize rate (finrank ℝ E) = K at K4 s3 ⊢
  have K0 : 0 < K := by linarith only [K4]
  let D := 2 * K * (n+2 : ℕ) * √T * L
  have D0 : 0 ≤ D := by positivity
  obtain ⟨b0,_,_,b⟩ := (Small.iff_integral (by omega)).mp s3
  have g : Small P (2*1) (fun x => ‖walk a A m T x‖^(n+1))
      ((K * (2*(n+1) : ℕ) * √T * L)^(n+1)) := by
    refine (Small.iff_integral (by norm_num)).mpr ⟨pow_nonneg b0 _,
      (cont_int P (by fun_prop)).aestronglyMeasurable,cont_int P (by fun_prop),?_⟩
    have e (z : ℝ) : z^(2*(n+1)) = (z^(n+1))^(2*1) := by rw [← pow_mul]; ring_nf
    rw [← e]
    refine (le_of_eq ?_).trans b
    simp only [norm_pow,norm_norm,e]
  obtain ⟨_,_,_,p⟩ := (Small.iff_integral le_rfl).mp (Small.mul (q := 1) s2.norm g)
  refine (Small.iff_integral (by omega)).mpr ⟨by positivity,(cont_int P cw).aestronglyMeasurable,
    cont_int P (by fun_prop),?_⟩
  have e : ∫ x, ‖walk a A m T x‖^(n+2) ∂P =
      ∫ x, ‖‖walk a A m T x‖ * ‖walk a A m T x‖^(n+1)‖^1 ∂P := by
    refine congrArg _ (funext fun x => ?_)
    rw [pow_one,Real.norm_of_nonneg (by positivity)]
    ring
  rw [e]
  refine p.trans ?_
  have w : 0 ≤ √(T:ℝ) * L := by positivity
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 4 * √T * (L * κ^(n+2)) ≤ D * κ^(n+2) := by
    have k : 4 ≤ 2 * K * (n+2 : ℕ) := by
      push_cast
      nlinarith only [K4,n0,mul_nonneg K0.le n0]
    have l := mul_le_mul_of_nonneg_right k w
    calc _ = 4 * (√T * L) * κ^(n+2) := by ring
      _ ≤ (2 * K * (n+2 : ℕ)) * (√T * L) * κ^(n+2) :=
        mul_le_mul_of_nonneg_right l (pow_nonneg κ0 _)
      _ = _ := by
        simp only [D]
        ring
  have h2 : K * (2*(n+1) : ℕ) * √T * L ≤ D := by
    have k : K * (2*(n+1) : ℕ) ≤ 2 * K * (n+2 : ℕ) := by
      push_cast
      nlinarith only [K0]
    calc _ = (K * (2*(n+1) : ℕ)) * (√T * L) := by ring
      _ ≤ (2 * K * (n+2 : ℕ)) * (√T * L) := mul_le_mul_of_nonneg_right k w
      _ = _ := by
        simp only [D]
        ring
  rw [pow_one]
  calc _ ≤ (D * κ^(n+2)) * D^(n+1) :=
        mul_le_mul h1 (pow_le_pow_left₀ b0 h2 _) (pow_nonneg b0 _) (by positivity)
    _ = (D * κ)^(n+2) := by ring
    _ = _ := rfl

open Module in
theorem walk_bound_pos (h : Limit R ν β P) (c : Cocycle a A m) {q : ℕ} (hq : 2 ≤ q) (hδ : 0 < δ)
    (small : Small P (4*q) m δ) (T : ℕ) :
    Small P q (walk a A m T) (16 * rate (finrank ℝ E) * q * √T * δ) := by
  have := h.prob
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.contm.continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M/δ) one_lt_two
  rw [div_lt_iff₀ hδ] at hn
  have K0 : 0 < rate (finrank ℝ E) := lt_of_lt_of_le (by norm_num) (rate_large _)
  let f (s : ℕ) (x : Cell → G) : E := shell δ s ‖m x‖ • m x
  have e : m = fun x => ∑ s ∈ range (n+1), f s x := by
    funext x
    simp only [f]
    rw [← sum_smul,shell_sum hδ n ((hM x trivial).trans hn.le),one_smul]
  have piece (s : ℕ) : Small P q (walk a A (f s) T)
      (2 * rate (finrank ℝ E) * q * √T * (2^s * δ) * (4/4^s)) :=
    level_bound h (c.scale (shell_cont hδ s)) (by positivity) (fun x => by
      rw [norm_smul,Real.norm_eq_abs,← abs_norm (m x),← abs_mul,abs_norm]
      exact shell_le hδ s (norm_nonneg (m x))) hq (by positivity)
      (piece_square h c hδ (by omega) small s) T
  have total := Small.sum (by omega) (s := range (n+1)) fun s _ => piece s
  refine (total.mono ?_).of_eq fun x => ?_
  · have t (s : ℕ) : 2 * rate (finrank ℝ E) * q * √T * (2^s * δ) * (4/4^s) =
        (8 * rate (finrank ℝ E) * q * √T * δ) * (1/2)^s := by
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,one_div,inv_pow]
      field_simp
      ring
    simp only [t]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le (n+1)) (by positivity)).trans_eq ?_
    ring
  · conv_lhs => rw [e]
    exact walk_sum _ f T x

omit [MeasurableSpace E] [BorelSpace E] in
open Module in
/-- **The norm of a walk.** -/
theorem walk_bound (h : Limit R ν β P) (c : Cocycle a A m) {q : ℕ} (hq : 2 ≤ q)
    (small : Small P (4*q) m δ) (T : ℕ) :
    Small P q (walk a A m T) (16 * rate (finrank ℝ E) * q * √T * δ) := by
  borelize E
  have := h.prob
  have K0 : 0 < rate (finrank ℝ E) := lt_of_lt_of_le (by norm_num) (rate_large _)
  have δ0 := small.nonneg
  refine ⟨by positivity,(cont_int P (c.walk_cont T)).aestronglyMeasurable,?_⟩
  let B := 16 * rate (finrank ℝ E) * q * √T
  have t : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (B * (δ + ε))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ENNReal.ofReal (B * δ))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto' _ _ ?_
    simp
  refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  have ε0 : 0 < ε := hε
  exact (walk_bound_pos h c hq (by positivity) (small.mono (by linarith only [ε0])) T).le

end

end
end Theory.WilsonLevels
