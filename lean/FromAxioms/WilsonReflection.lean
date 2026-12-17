import Mathlib

/-!
# Reflection forms from real matrix coefficients

Generate a kernel by sums of real rank-one kernels. This accounts for
both the real and imaginary parts of a unitary matrix without using
an irreducibility assumption or a central element.
-/
namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

variable {X : Type*} [TopologicalSpace X]

inductive Squares : (X → X → ℝ) → Prop
  | basic (f : X → ℝ) (h : Continuous f) : Squares (fun x y => f x * f y)
  | add {K L : X → X → ℝ} : Squares K → Squares L → Squares (fun x y => K x y + L x y)

namespace Squares

variable {K L : X → X → ℝ}

theorem constant {c : ℝ} (hc : 0 ≤ c) : Squares (fun _ _ : X => c) := by
  simpa only [Real.mul_self_sqrt hc] using
    (basic (fun _ : X => √c) continuous_const)

theorem mul (h : Squares K) (g : Squares L) : Squares (fun x y => K x y * L x y) := by
  induction h with
  | basic f hf =>
    induction g with
    | basic v hv =>
      have e : (fun x y => f x * f y * (v x * v y)) =
          (fun x y => (f x * v x) * (f y * v y)) :=
        funext fun x => funext fun y => mul_mul_mul_comm _ _ _ _
      rw [e]
      exact basic _ (hf.mul hv)
    | add _ _ ih ik =>
      simp only [mul_add]
      exact ih.add ik
  | add _ _ ih ik =>
    simp only [add_mul]
    exact ih.add ik

theorem scale (h : Squares K) {c : ℝ} (p : 0 ≤ c) : Squares (fun x y => c * K x y) :=
  (constant p).mul h

theorem power (h : Squares K) (k : ℕ) : Squares (fun x y => K x y ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact constant zero_le_one
  | succ k ih => simp only [pow_succ]; exact ih.mul h

theorem sum {I : Type*} (s : Finset I) (f : I → X → X → ℝ) (h : ∀ i, Squares (f i)) :
    Squares (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant le_rfl
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem cont (h : Squares K) : Continuous (fun p : X × X => K p.1 p.2) := by
  induction h with
  | basic f hf => exact (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  | add _ _ ih ik => exact ih.add ik

theorem symmetric (h : Squares K) (x y : X) : K x y = K y x := by
  induction h with
  | basic f _ => exact mul_comm _ _
  | add _ _ ih ik => exact congrArg₂ (· + ·) ih ik

theorem positive [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (h : Squares K) :
    0 ≤ ∫ p : X × X, K p.1 p.2 ∂μ.prod μ := by
  induction h with
  | basic f hf =>
    rw [integral_prod_mul]
    exact mul_self_nonneg _
  | add r s ih ik =>
    rw [integral_add (r.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (s.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact add_nonneg ih ik

end Squares

end
end FromAxioms.WilsonTransfer

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

variable {X : Type*} [TopologicalSpace X] {K : X → X → ℝ}

theorem Squares.diagonal (h : Squares K) (x y : X) :
    2 * |K x y| ≤ K x x + K y y := by
  induction h with
  | basic f _ =>
    rw [abs_mul]
    nlinarith only [sq_nonneg (|f x| - |f y|),sq_abs (f x),sq_abs (f y)]
  | @add r s _ _ ih ik =>
    linarith only [ih,ik,abs_add_le (r x y) (s x y)]

def series (n : ℕ) (u : ℝ) := ∑ i ∈ range n, u ^ i / (Nat.factorial i : ℝ)

theorem series_exp (u : ℝ) : HasSum (fun i : ℕ => u ^ i / (Nat.factorial i : ℝ)) (exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

theorem series_le (n : ℕ) (u : ℝ) : |series n u| ≤ exp |u| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_div,abs_pow,Nat.abs_cast]
  exact sum_le_hasSum (range n) (fun _ _ => by positivity) (series_exp |u|)

theorem Squares.series (h : Squares K) (n : ℕ) :
    Squares (fun x y => WilsonTransfer.series n (K x y)) := by
  refine Squares.sum (range n) (fun i x y => K x y ^ i / (Nat.factorial i : ℝ))
    (fun i => ?_)
  simp only [div_eq_inv_mul]
  exact (h.power i).scale (by positivity)

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsFiniteMeasure μ]

theorem Squares.exponential (h : Squares K) {F : X → ℝ} (hf : Continuous F) :
    0 ≤ ∫ p : X × X, F p.1 * F p.2 * exp (K p.1 p.2) ∂μ.prod μ := by
  let S (n : ℕ) (x y : X) := F x * F y * WilsonTransfer.series n (K x y)
  have a (n : ℕ) : Squares (S n) := (basic F hf).mul (h.series n)
  let B := fun p : X × X => |F p.1 * F p.2| * exp |K p.1 p.2|
  have b : Continuous B :=
    ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).abs.mul h.cont.abs.rexp
  have v : Tendsto (fun n => ∫ p : X × X, S n p.1 p.2 ∂μ.prod μ) atTop
      (𝓝 (∫ p : X × X, F p.1 * F p.2 * exp (K p.1 p.2) ∂μ.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun n => (a n).cont.aestronglyMeasurable)
      (b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · dsimp only [S]
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (series_le n _) (abs_nonneg _)
    exact ((series_exp _).tendsto_sum_nat).const_mul _
  exact ge_of_tendsto v (Eventually.of_forall fun n => (a n).positive μ)

end
end FromAxioms.WilsonTransfer

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

open Matrix
open scoped ComplexConjugate
variable {G N E : Type} [Group G] [TopologicalSpace G]
  [Fintype N] [DecidableEq N]

/-- A continuous unitary representation. The centre may be trivial. -/
structure Colour (G N : Type) [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] where
  ρ : G →* Matrix N N ℂ
  cont : Continuous ρ
  unitary : ∀ g, ρ g⁻¹ = (ρ g)ᴴ

namespace Colour
variable (R : Colour G N)

def trace (g : G) : ℝ := (R.ρ g).trace.re / (Fintype.card N : ℝ)

theorem cont_trace : Continuous R.trace := by
  have := R.cont
  unfold trace
  fun_prop

theorem identity [Nonempty N] : R.trace 1 = 1 := by
  simp [trace,div_self,Fintype.card_ne_zero]

theorem cyclic (g h : G) : R.trace (g*h) = R.trace (h*g) := by
  simp [trace,Matrix.trace_mul_comm (R.ρ g)]

theorem inverse (g : G) : R.trace g⁻¹ = R.trace g := by
  simp [trace,R.unitary]

theorem invariant (u g : G) : R.trace (u * g * u⁻¹) = R.trace g := by
  rw [R.cyclic,inv_mul_cancel_left]

theorem entries (x y : G) :
    R.trace (x * y⁻¹) = (Fintype.card N : ℝ)⁻¹ *
      ∑ i, ∑ j, ((R.ρ x i j).re * (R.ρ y i j).re + (R.ρ x i j).im * (R.ρ y i j).im) := by
  simp only [trace,map_mul,R.unitary,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,Complex.star_def,Complex.conj_re,
    Complex.conj_im,mul_neg,sub_neg_eq_add,div_eq_inv_mul]

theorem squares {X : Type} [TopologicalSpace X] {u : X → G} (h : Continuous u) :
    Squares (fun x y => R.trace (u x * (u y)⁻¹)) := by
  simp_rw [R.entries]
  apply Squares.scale _ (by positivity)
  have c := R.cont.comp h
  refine Squares.sum univ (fun i x y => ∑ j, ((R.ρ (u x) i j).re * (R.ρ (u y) i j).re +
      (R.ρ (u x) i j).im * (R.ρ (u y) i j).im)) (fun i => ?_)
  refine Squares.sum univ (fun j x y => (R.ρ (u x) i j).re * (R.ρ (u y) i j).re +
    (R.ρ (u x) i j).im * (R.ρ (u y) i j).im) (fun j => ?_)
  have e : Continuous (fun x => R.ρ (u x) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp c)
  exact (Squares.basic _ (Complex.continuous_re.comp e)).add (Squares.basic _ (Complex.continuous_im.comp e))

theorem bound [Nonempty N] (g : G) : |R.trace g| ≤ 1 := by
  have h := (R.squares (continuous_id : Continuous (id : G → G))).diagonal g 1
  simp only [id_eq,mul_inv_cancel,inv_one,mul_one,R.identity] at h
  linarith only [h]

end Colour

end
end FromAxioms.WilsonTransfer

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

open Matrix
open scoped ComplexConjugate
variable {G N E : Type} [Group G] [TopologicalSpace G]
  [Fintype N] [DecidableEq N]

namespace Colour
variable (R : Colour G N) [Fintype E]

def interaction (x y : E → G) : ℝ := ∑ e, R.trace (x e * (y e)⁻¹)

/-- The timelike plaquettes in temporal gauge, including the constant term in the energy. -/
def kernel (β : ℝ) (x y : E → G) : ℝ :=
  exp (-β * ((Fintype.card E : ℝ) - R.interaction x y))

theorem gram {X : Type} [TopologicalSpace X] {u : X → E → G} (hu : Continuous u) :
    Squares (fun x y => R.interaction (u x) (u y)) :=
  Squares.sum univ (fun e x y => R.trace (u x e * (u y e)⁻¹))
    (fun e => R.squares ((continuous_apply e).comp hu))

theorem kernel_cont (β : ℝ) :
    Continuous (fun p : (E → G) × (E → G) => R.kernel β p.1 p.2) :=
  (continuous_const.mul (continuous_const.sub
    (R.gram (continuous_id : Continuous (id : (E → G) → E → G))).cont)).rexp

theorem symmetric (β : ℝ) (x y : E → G) : R.kernel β x y = R.kernel β y x := by
  have h : R.interaction x y = R.interaction y x :=
    (R.gram (continuous_id : Continuous (id : (E → G) → E → G))).symmetric x y
  rw [kernel,kernel,h]

theorem bounds [Nonempty N] {β : ℝ} (hb : 0 ≤ β) (x y : E → G) :
    exp (-2 * β * Fintype.card E) ≤ R.kernel β x y ∧ R.kernel β x y ≤ 1 := by
  have h : |R.interaction x y| ≤ (Fintype.card E : ℝ) := by
    unfold interaction
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using (sum_le_sum (s := univ) (fun (e : E) _ => R.bound (x e * (y e)⁻¹)))
  rw [kernel,exp_le_exp,exp_le_one_iff]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hb]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sub_nonneg.mpr (abs_le.mp h).2)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The measure and function can contain the full weight of one half of the lattice.
Only the boundary links enter the kernel. -/
theorem reflection {β : ℝ} (hb : 0 ≤ β) {u : X → E → G} (hu : Continuous u)
    {F : X → ℝ} (hf : Continuous F) :
    0 ≤ ∫ p : X × X, F p.1 * F p.2 * R.kernel β (u p.1) (u p.2) ∂μ.prod μ := by
  have h := mul_nonneg (exp_pos (-β * Fintype.card E)).le
    (((R.gram hu).scale hb).exponential μ hf)
  rw [← integral_const_mul] at h
  refine h.trans_eq ?_
  apply integral_congr_ae
  filter_upwards with p
  unfold kernel
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

end Colour

end
end FromAxioms.WilsonTransfer

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

omit [SecondCountableTopology Y] in
theorem average_cont [T2Space X] {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y ∂μ) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ)

theorem split [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {f : X × Y → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂ν.prod μ) = ∫ x, ∫ y, f (x,y) ∂μ ∂ν :=
  integral_prod _ (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end
end FromAxioms.WilsonTransfer
