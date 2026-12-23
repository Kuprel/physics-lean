import math.WilsonScore
import math.WilsonGenerators

/-!
# Exponential decay from integration by parts along many flows

Let a measure P have the scores f j k along flows φ j k, where j < T numbers steps and k the
generators X k of `math.WilsonGenerators`. Suppose that each flow of the step j multiplies the
matrix function U on the right by the one-parameter group of X k, and that the scores of a later
step do not change along the flows of an earlier one. Put S j = ∑ k, f j k X k. For every function
τ which none of the flows changes, integration by parts gives

  E tr U (1 - τ S j) B = E (1 + C τ) tr U B

when B does not change along the flows of the step j (`turn_step`). The matrices S j are skew. If
J j bounds the derivatives of the scores, then E ‖S j B‖² ≤ C E (J j) ‖B‖² (`turn_square`). With
τ = 1/(J j) for each step and the inequality of Cauchy and Schwarz this gives `tower_bound`:

  (E tr U)² ≤ N² E ∏ j, (1 + C/(J j))⁻¹.
-/

set_option autoImplicit false

namespace Theory.WilsonTower
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonFrobenius
open Theory.WilsonGenerators Theory.WilsonScore
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  {R : Colour G N} {K : Type} [Fintype K] {C : ℝ} (g : Generators R K C)

/-! ## Sums over the generators with weights -/

/-- The dual of Bessel's inequality. -/
theorem combine_le (c : K → ℝ) : ‖∑ k, c k • g.X k‖^2 ≤ ∑ k, c k^2 := by
  set Y := ∑ k, c k • g.X k with hY
  have a : ‖Y‖^2 = ∑ k, c k * ⟪g.X k,Y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hY]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_left _ _ _
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c fun k => ⟪g.X k,Y⟫_ℝ
  rw [← a] at b
  have d := b.trans (mul_le_mul_of_nonneg_left (g.bessel Y)
    (Finset.sum_nonneg fun k _ => sq_nonneg (c k)))
  rcases (sq_nonneg ‖Y‖).eq_or_lt with z | z
  · rw [← z]
    exact Finset.sum_nonneg fun k _ => sq_nonneg (c k)
  refine le_of_mul_le_mul_right ?_ z
  rwa [← sq]

/-- A sum over two generators against the matrix of the inner products of X k B. -/
theorem weight_sum (B : Matrix N N ℂ) (Q : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ →ₗ[ℝ] ℝ) {q : ℝ}
    (hq : 0 ≤ q) (h : ∀ Y : Matrix N N ℂ, Yᴴ = -Y → Q Y Y ≤ q * ‖Y‖^2) :
    ∑ k, ∑ l, ⟪g.X k * B,g.X l * B⟫_ℝ * Q (g.X k) (g.X l) ≤ q * (C * ‖B‖^2) := by
  let b := stdOrthonormalBasis ℝ (Matrix N N ℂ)
  let Y (i) : Matrix N N ℂ := ∑ k, ⟪g.X k * B,b i⟫_ℝ • g.X k
  have sk (i) : (Y i)ᴴ = -Y i := by
    simp only [Y,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,star_trivial,g.skew,smul_neg,
      Finset.sum_neg_distrib]
  have e : ∑ k, ∑ l, ⟪g.X k * B,g.X l * B⟫_ℝ * Q (g.X k) (g.X l) = ∑ i, Q (Y i) (Y i) := by
    have p (k l : K) : ⟪g.X k * B,g.X l * B⟫_ℝ =
        ∑ i, ⟪g.X k * B,b i⟫_ℝ * ⟪g.X l * B,b i⟫_ℝ := by
      rw [← b.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (g.X l * B)]
    have q (i) : Q (Y i) (Y i) = ∑ k, ∑ l, ⟪g.X k * B,b i⟫_ℝ * ⟪g.X l * B,b i⟫_ℝ *
        Q (g.X k) (g.X l) := by
      simp only [Y,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [p,q,Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
  rw [e]
  refine (Finset.sum_le_sum fun i _ => h _ (sk i)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hq
  refine (Finset.sum_le_sum fun i _ => combine_le g _).trans_eq ?_
  rw [Finset.sum_comm,← g.sum_left]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← b.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

/-! ## The steps -/

/-- The derivative of a trace. -/
theorem trace_deriv {M : ℝ → Matrix N N ℂ} {M' : Matrix N N ℂ} {t : ℝ} (h : HasDerivAt M M' t)
    (Z : Matrix N N ℂ) : HasDerivAt (fun s => (M s * Z).trace.re) (M' * Z).trace.re t := by
  let L : Matrix N N ℂ →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ (Matrix.traceLinearMap N ℝ ℂ)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h.mul_const Z)

section
variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]

/-- Flows for the steps j < T and the generators k, with their scores f. The function U is
multiplied on the right, and J j bounds the derivatives of the scores of the step j. -/
structure Tower (P : Measure Ω) (T : ℕ) (φ : ℕ → K → ℝ → Ω → Ω) (f : ℕ → K → Ω → ℝ)
    (c : ℕ → K → K → Ω → ℝ) (J : ℕ → Ω → ℝ) (U : Ω → Matrix N N ℂ) : Prop where
  score : ∀ j < T, ∀ k, Score P (φ j k) (f j k)
  cross_cont : ∀ j < T, ∀ k l, Continuous (c j k l)
  cross : ∀ j < T, ∀ k l x, HasDerivAt (fun t => f j l (φ j k t x)) (c j k l x) 0
  later : ∀ i < T, ∀ j < i, ∀ k l t x, f i l (φ j k t x) = f i l x
  J_cont : ∀ j < T, Continuous (J j)
  J_pos : ∀ j < T, ∀ x, 0 < J j x
  J_still : ∀ i < T, ∀ j < T, ∀ k t x, J i (φ j k t x) = J i x
  bound : ∀ j < T, ∀ x, ∀ B : Matrix N N ℂ,
    ∑ k, ∑ l, ⟪g.X k * B,g.X l * B⟫_ℝ * c j k l x ≤ J j x * (C * ‖B‖^2)
  cont : Continuous U
  norm : ∀ x, ‖U x‖^2 ≤ Fintype.card N
  turn : ∀ j < T, ∀ k x, HasDerivAt (fun t => U (φ j k t x)) (U x * g.X k) 0

/-- The sum of the generators with the scores as coefficients. -/
def pull (f : ℕ → K → Ω → ℝ) (j : ℕ) (x : Ω) : Matrix N N ℂ := ∑ k, f j k x • g.X k

/-- The factor of one step. -/
def layer (f : ℕ → K → Ω → ℝ) (J : ℕ → Ω → ℝ) (j : ℕ) (x : Ω) : Matrix N N ℂ :=
  (J j x + C)⁻¹ • (J j x • (1 : Matrix N N ℂ) - pull g f j x)

/-- The product of the factors of the steps j, ..., j+n-1. -/
def tower (f : ℕ → K → Ω → ℝ) (J : ℕ → Ω → ℝ) : ℕ → ℕ → Ω → Matrix N N ℂ
  | 0, _, _ => 1
  | n+1, j, x => layer g f J j x * tower f J n (j+1) x

omit [TopologicalSpace Ω] [MeasurableSpace Ω] in
theorem pull_skew (f : ℕ → K → Ω → ℝ) (j : ℕ) (x : Ω) : (pull g f j x)ᴴ = -pull g f j x := by
  simp only [pull,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,star_trivial,g.skew,smul_neg,
    Finset.sum_neg_distrib]

/-- The norm of a multiple of the identity minus a skew matrix. -/
theorem skew_square {S : Matrix N N ℂ} (h : Sᴴ = -S) (a : ℝ) (B : Matrix N N ℂ) :
    ‖(a • (1 : Matrix N N ℂ) - S) * B‖^2 = a^2 * ‖B‖^2 + ‖S * B‖^2 := by
  have z : ⟪B,S * B⟫_ℝ = 0 := by
    have e : ⟪S * B,B⟫_ℝ = -⟪B,S * B⟫_ℝ := by
      rw [inner_def,inner_def,Matrix.conjTranspose_mul,h,Matrix.mul_neg,Matrix.neg_mul,
        Matrix.trace_neg,Complex.neg_re,Matrix.mul_assoc]
    rw [real_inner_comm] at e
    linarith only [e]
  rw [sub_mul,smul_mul_assoc,Matrix.one_mul,norm_sub_sq_real,real_inner_smul_left,z,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  ring

variable {g} [CompactSpace Ω] [BorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ}
  {φ : ℕ → K → ℝ → Ω → Ω} {f : ℕ → K → Ω → ℝ} {c : ℕ → K → K → Ω → ℝ} {J : ℕ → Ω → ℝ}
  {U : Ω → Matrix N N ℂ}

section
variable (t : Tower g P T φ f c J U) (hC : 0 ≤ C)
include t

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] in
theorem Tower.pull_cont {j : ℕ} (hj : j < T) : Continuous (pull g f j) :=
  continuous_finsetSum _ fun k _ => (t.score j hj k).cont.smul continuous_const

include hC

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] in
theorem Tower.sum_pos {j : ℕ} (hj : j < T) (x : Ω) : 0 < J j x + C := by
  linarith only [t.J_pos j hj x,hC]

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] in
theorem Tower.inv_cont {j : ℕ} (hj : j < T) : Continuous fun x => (J j x + C)⁻¹ :=
  ((t.J_cont j hj).add continuous_const).inv₀ fun x => (t.sum_pos hC hj x).ne'

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] in
theorem Tower.layer_cont {j : ℕ} (hj : j < T) : Continuous (layer g f J j) := by
  have a := t.inv_cont hC hj
  have b := t.J_cont j hj
  have d := t.pull_cont hj
  unfold layer
  fun_prop

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] in
theorem Tower.tower_cont (n : ℕ) : ∀ j, j + n ≤ T → Continuous (tower g f J n j) := by
  induction n with
  | zero => exact fun j _ => continuous_const
  | succ n ih => exact fun j hj => (t.layer_cont hC (by omega)).mul (ih (j+1) (by omega))

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] hC in
/-- Later factors do not change along the flows of an earlier step. -/
theorem Tower.tower_still (n : ℕ) {i : ℕ} (k : K) (s : ℝ) (x : Ω) :
    ∀ j, i < j → j + n ≤ T → tower g f J n j (φ i k s x) = tower g f J n j x := by
  induction n with
  | zero => exact fun j _ _ => rfl
  | succ n ih =>
    intro j h hj
    rw [tower,tower,ih (j+1) (by omega) (by omega)]
    congr 1
    simp only [layer,pull,t.J_still j (by omega) i (by omega),t.later j (by omega) i h]

/-- **One step for the mean trace.** -/
theorem Tower.turn_step {j : ℕ} (hj : j < T) {B : Ω → Matrix N N ℂ} (cB : Continuous B)
    (still : ∀ k s x, B (φ j k s x) = B x) :
    ∫ x, (U x * (layer g f J j x * B x)).trace.re ∂P = ∫ x, (U x * B x).trace.re ∂P := by
  have cU := t.cont
  have ci := t.inv_cont hC hj
  have cJ := t.J_cont j hj
  let F (k : K) (x : Ω) : ℝ := (J j x + C)⁻¹ * (U x * (g.X k * B x)).trace.re
  let F' (k : K) (x : Ω) : ℝ := (J j x + C)⁻¹ * (U x * g.X k * (g.X k * B x)).trace.re
  have cF (k : K) : Continuous (F k) :=
    ci.mul (trace_cont (cU.mul (continuous_const.mul cB)))
  have cF' (k : K) : Continuous (F' k) :=
    ci.mul (trace_cont ((cU.mul continuous_const).mul (continuous_const.mul cB)))
  have part (k : K) : ∫ x, F' k x ∂P = ∫ x, F k x * f j k x ∂P := by
    refine (t.score j hj k).parts _ _ (cF k) (cF' k) fun x => ?_
    simp only [F,t.J_still j hj j hj,still]
    exact (trace_deriv (t.turn j hj k x) _).const_mul _
  have total (x : Ω) : ∑ k, F' k x = -(C * ((J j x + C)⁻¹ * (U x * B x).trace.re)) := by
    simp only [F',← Finset.mul_sum]
    have e : ∑ k, (U x * g.X k * (g.X k * B x)).trace.re = -(C * (U x * B x).trace.re) := by
      have q (k : K) : U x * g.X k * (g.X k * B x) = -(U x * ((g.X k)ᴴ * g.X k) * B x) := by
        rw [g.skew]
        noncomm_ring
      simp only [q]
      rw [← Complex.re_sum,← Matrix.trace_sum,Finset.sum_neg_distrib,← Finset.sum_mul,
        ← Finset.mul_sum,g.casimir,mul_smul_comm,mul_one,smul_mul_assoc,Matrix.trace_neg,
        Matrix.trace_smul,Complex.neg_re,Complex.real_smul,Complex.re_ofReal_mul]
    rw [e]
    ring
  have split (x : Ω) : (U x * (layer g f J j x * B x)).trace.re =
      (J j x + C)⁻¹ * J j x * (U x * B x).trace.re - ∑ k, F k x * f j k x := by
    have a : U x * (layer g f J j x * B x) = ((J j x + C)⁻¹ * J j x) • (U x * B x) -
        ∑ k, ((J j x + C)⁻¹ * f j k x) • (U x * (g.X k * B x)) := by
      simp only [layer,pull,smul_sub,sub_mul,mul_sub,smul_smul,smul_mul_assoc,mul_smul_comm,
        Matrix.one_mul,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum]
    rw [a,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_sum,Complex.sub_re,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    ring
  have cUB : Continuous fun x => (U x * B x).trace.re := trace_cont (cU.mul cB)
  simp only [split]
  rw [integral_sub (compact_int (f := fun x => (J j x + C)⁻¹ * J j x * (U x * B x).trace.re)
      (by fun_prop)) (compact_int (f := fun x => ∑ k, F k x * f j k x)
      (continuous_finsetSum _ fun k _ => (cF k).mul (t.score j hj k).cont)),
    integral_finsetSum _ fun k _ => compact_int (f := fun x => F k x * f j k x)
      ((cF k).mul (t.score j hj k).cont)]
  simp only [← part]
  rw [← integral_finsetSum _ fun k _ => compact_int (cF' k)]
  simp only [total]
  rw [← integral_sub (compact_int (f := fun x => (J j x + C)⁻¹ * J j x * (U x * B x).trace.re)
    (by fun_prop)) (compact_int (f := fun x => -(C * ((J j x + C)⁻¹ * (U x * B x).trace.re)))
      (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have := (t.sum_pos hC hj x).ne'
  dsimp only
  field_simp
  ring

/-- **One step for the mean square.** -/
theorem Tower.square_step {j : ℕ} (hj : j < T) {B : Ω → Matrix N N ℂ} (cB : Continuous B)
    (still : ∀ k s x, B (φ j k s x) = B x) {w : Ω → ℝ} (cw : Continuous w) (w0 : ∀ x, 0 ≤ w x)
    (ws : ∀ k s x, w (φ j k s x) = w x) :
    ∫ x, w x * ‖layer g f J j x * B x‖^2 ∂P ≤
      ∫ x, w x * (J j x / (J j x + C)) * ‖B x‖^2 ∂P := by
  have ci := t.inv_cont hC hj
  have cJ := t.J_cont j hj
  have cf (k : K) := (t.score j hj k).cont
  have cc := t.cross_cont j hj
  let v (x : Ω) : ℝ := w x * (J j x + C)⁻¹^2
  have cv : Continuous v := by fun_prop
  let H (k l : K) (x : Ω) : ℝ := v x * ⟪g.X k * B x,g.X l * B x⟫_ℝ
  have cH (k l : K) : Continuous (H k l) := by fun_prop
  have part (k l : K) : ∫ x, H k l x * c j k l x ∂P = ∫ x, H k l x * f j l x * f j k x ∂P := by
    refine (t.score j hj k).parts (fun x => H k l x * f j l x) (fun x => H k l x * c j k l x)
      ((cH k l).mul (cf l)) ((cH k l).mul (cc k l)) fun x => ?_
    simp only [H,v,still,ws,t.J_still j hj j hj]
    exact (t.cross j hj k l x).const_mul _
  have square (x : Ω) : v x * ‖pull g f j x * B x‖^2 = ∑ k, ∑ l, H k l x * f j l x * f j k x := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [pull,Finset.sum_mul,smul_mul_assoc,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,Finset.mul_sum,H]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have s : ⟪g.X l * B x,g.X k * B x⟫_ℝ = ⟪g.X k * B x,g.X l * B x⟫_ℝ := real_inner_comm _ _
    rw [s]
    ring
  have mean : ∫ x, v x * ‖pull g f j x * B x‖^2 ∂P ≤ ∫ x, v x * (J j x * (C * ‖B x‖^2)) ∂P := by
    simp only [square]
    rw [integral_finsetSum _ fun k _ => compact_int
      (f := fun x => ∑ l, H k l x * f j l x * f j k x) (continuous_finsetSum _ fun l _ =>
        ((cH k l).mul (cf l)).mul (cf k))]
    have e (k : K) : ∫ x, ∑ l, H k l x * f j l x * f j k x ∂P =
        ∫ x, ∑ l, H k l x * c j k l x ∂P := by
      rw [integral_finsetSum _ fun l _ => compact_int (f := fun x => H k l x * f j l x * f j k x)
          (((cH k l).mul (cf l)).mul (cf k)),
        integral_finsetSum _ fun l _ => compact_int (f := fun x => H k l x * c j k l x)
          ((cH k l).mul (cc k l))]
      exact Finset.sum_congr rfl fun l _ => (part k l).symm
    simp only [e]
    rw [← integral_finsetSum _ fun k _ => compact_int (f := fun x => ∑ l, H k l x * c j k l x)
      (continuous_finsetSum _ fun l _ => (cH k l).mul (cc k l))]
    refine integral_mono (compact_int (continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun l _ => (cH k l).mul (cc k l)))
      (compact_int (f := fun x => v x * (J j x * (C * ‖B x‖^2))) (by fun_prop)) fun x => ?_
    have b := mul_le_mul_of_nonneg_left (t.bound j hj x (B x))
      (show 0 ≤ v x from mul_nonneg (w0 x) (sq_nonneg _))
    refine (le_of_eq ?_).trans b
    simp only [H,Finset.mul_sum,mul_assoc]
  have split (x : Ω) : w x * ‖layer g f J j x * B x‖^2 =
      v x * (J j x^2 * ‖B x‖^2) + v x * ‖pull g f j x * B x‖^2 := by
    rw [layer,smul_mul_assoc,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      skew_square (pull_skew g f j x)]
    simp only [v]
    ring
  have cp := t.pull_cont hj
  simp only [split]
  rw [integral_add (compact_int (f := fun x => v x * (J j x^2 * ‖B x‖^2)) (by fun_prop))
    (compact_int (f := fun x => v x * ‖pull g f j x * B x‖^2) (by fun_prop))]
  refine (add_le_add le_rfl mean).trans_eq ?_
  rw [← integral_add (compact_int (f := fun x => v x * (J j x^2 * ‖B x‖^2)) (by fun_prop))
    (compact_int (f := fun x => v x * (J j x * (C * ‖B x‖^2))) (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have := (t.sum_pos hC hj x).ne'
  simp only [v]
  field_simp

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure P] in
theorem Tower.weight_cont {j : ℕ} (hj : j < T) : Continuous fun x => J j x / (J j x + C) := by
  simp only [div_eq_mul_inv]
  exact (t.J_cont j hj).mul (t.inv_cont hC hj)

/-- The mean trace does not change when all factors are inserted. -/
theorem Tower.trace_all (n : ℕ) : ∀ j, j + n ≤ T →
    ∫ x, (U x * tower g f J n j x).trace.re ∂P = ∫ x, (U x).trace.re ∂P := by
  induction n with
  | zero =>
    intro j _
    simp only [tower,Matrix.mul_one]
  | succ n ih =>
    intro j hj
    simp only [tower]
    rw [t.turn_step hC (by omega) (t.tower_cont hC n (j+1) (by omega)) fun k s x =>
      t.tower_still n k s x (j+1) (by omega) (by omega)]
    exact ih (j+1) (by omega)

/-- The mean square of the product of the factors. -/
theorem Tower.square_all (n : ℕ) : ∀ j, j + n ≤ T → ∀ w : Ω → ℝ, Continuous w → (∀ x, 0 ≤ w x) →
    (∀ i < T, ∀ k s x, w (φ i k s x) = w x) →
    ∫ x, w x * ‖tower g f J n j x‖^2 ∂P ≤
      ∫ x, w x * (∏ i ∈ Finset.range n, J (j+i) x / (J (j+i) x + C)) * Fintype.card N ∂P := by
  induction n with
  | zero =>
    intro j _ w cw w0 ws
    refine le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
    have o : ‖(1 : Matrix N N ℂ)‖^2 = Fintype.card N := by
      have := norm_sq R 1
      rwa [map_one] at this
    simp only [tower,o,Finset.range_zero,Finset.prod_empty,mul_one]
  | succ n ih =>
    intro j hj w cw w0 ws
    simp only [tower]
    refine (t.square_step hC (by omega) (t.tower_cont hC n (j+1) (by omega)) (fun k s x =>
      t.tower_still n k s x (j+1) (by omega) (by omega)) cw w0 (ws j (by omega))).trans ?_
    refine (ih (j+1) (by omega) (fun x => w x * (J j x / (J j x + C)))
      (cw.mul (t.weight_cont hC (by omega)))
      (fun x => mul_nonneg (w0 x) (div_nonneg (t.J_pos j (by omega) x).le
        (t.sum_pos hC (by omega) x).le)) fun i hi k s x => ?_).trans_eq ?_
    · simp only [ws i hi,t.J_still j (by omega) i hi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Finset.prod_range_succ']
    simp only [add_zero,show ∀ i, j + 1 + i = j + (i + 1) by intro i; ring]
    ring

/-- **The decay of a mean trace.** -/
theorem Tower.tower_bound : (∫ x, (U x).trace.re ∂P)^2 ≤
    (Fintype.card N : ℝ)^2 * ∫ x, ∏ j ∈ Finset.range T, J j x / (J j x + C) ∂P := by
  have cU := t.cont
  have cB := t.tower_cont hC T 0 (by omega)
  rw [← t.trace_all hC T 0 (by omega)]
  have cs := cauchy_sum (P := P) (K := Unit) (f := fun _ x => ‖tower g f J T 0 x‖)
    (g := fun _ x => ‖U x‖) (fun _ => cB.norm) fun _ => cU.norm
  simp only [Finset.univ_unique,Finset.sum_singleton] at cs
  have low : |∫ x, (U x * tower g f J T 0 x).trace.re ∂P| ≤
      ∫ x, ‖U x‖ * ‖tower g f J T 0 x‖ ∂P := by
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (compact_int (trace_cont (cU.mul cB)).abs) (compact_int (cU.norm.mul cB.norm)) fun x => ?_)
    have i := abs_real_inner_le_norm (U x)ᴴ (tower g f J T 0 x)
    rwa [inner_def,Matrix.conjTranspose_conjTranspose,Matrix.frobenius_norm_conjTranspose] at i
  have a : (∫ x, (U x * tower g f J T 0 x).trace.re ∂P)^2 ≤
      (∫ x, ‖U x‖ * ‖tower g f J T 0 x‖ ∂P)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) low 2
  have b : ∫ x, ‖U x‖^2 ∂P ≤ Fintype.card N := by
    refine (integral_mono (compact_int (cU.norm.pow 2)) (integrable_const _) t.norm).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  have d := t.square_all hC T 0 (by omega) (fun _ => 1) continuous_const (fun _ => zero_le_one)
    fun _ _ _ _ _ => rfl
  simp only [one_mul,zero_add] at d
  rw [integral_mul_const] at d
  have p0 : 0 ≤ ∫ x, ‖tower g f J T 0 x‖^2 ∂P := integral_nonneg fun x => sq_nonneg _
  refine (a.trans cs).trans ((mul_le_mul d b (integral_nonneg fun x => sq_nonneg _)
    (p0.trans d)).trans_eq ?_)
  ring

end
end
end
end Theory.WilsonTower
