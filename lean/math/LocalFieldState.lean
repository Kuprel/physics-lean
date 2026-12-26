import math.BoundedInteraction

/-!
# A bounded-energy probe for the interacting square

The displacement is one on the unit square and decreases linearly
in each coordinate over the adjacent unit strips. Both wrap-around
edges and tori smaller than the support are included.
-/
namespace Theory.PlateauProbe
open QuarticLattice MassiveGreen LocalQuartic Finset MeasureTheory ProbabilityTheory
noncomputable section
variable {n : ℕ}

def height (i : Axis n) : ℕ :=
  min (n+1) (max (2*(n+1)-i.val) (i.val+(n+1)-(n+1)*(n+1)))

def ramp (i : Axis n) : ℝ := height i * spacing n
def shape (n : ℕ) (i : Site n) := ramp i.1 * ramp i.2

theorem interval (i : Axis n) : 0 ≤ ramp i ∧ ramp i ≤ 1 := by
  have h : height i ≤ n+1 := min_le_left _ _
  unfold ramp spacing
  constructor
  · positivity
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h

theorem flat (i : Axis n) (hi : i.val < n+1) : ramp i = 1 := by
  have h : height i = n+1 := min_eq_left (le_max_of_le_left (by omega))
  simp only [ramp,h,spacing,Nat.cast_add,Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

theorem plateau (n : ℕ) : Plateau (shape n) := by
  intro i
  unfold shape
  rw [flat _ i.1.isLt,flat _ i.2.isLt,mul_one]

theorem bounded (i : Site n) : |shape n i| ≤ 1 := by
  unfold shape
  rw [abs_of_nonneg (mul_nonneg (interval _).1 (interval _).1)]
  exact mul_le_one₀ (interval _).2 (interval _).1 (interval _).2

theorem adjacent (i : Axis n) :
    height (i+1) ≤ height i + 1 ∧ height i ≤ height (i+1) + 1 := by
  have e : (i+1).val = if i.val + 1 = (n+1)*(n+1) then 0 else i.val+1 := by
    have u := Fin.val_add_one (n := (n+1)*n+n) i
    have r : i = Fin.last ((n+1)*n+n) ↔ i.val+1 = (n+1)*(n+1) := by
      rw [Fin.ext_iff,Fin.val_last]
      exact ⟨fun x => congrArg Nat.succ x, fun x => Nat.succ.inj x⟩
    simp only [r] at u
    exact u
  unfold height
  rw [e]
  split <;> omega

theorem lipschitz (i : Axis n) : |ramp (i+1)-ramp i| ≤ spacing n := by
  have r (a b : ℕ) (h : a ≤ b+1) : (a:ℝ) * spacing n - b * spacing n ≤ spacing n := by
    have y : (a:ℝ) ≤ b+1 := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right y (spacing_pos n).le]
  exact abs_sub_le_iff.mpr ⟨r _ _ (adjacent i).1,r _ _ (adjacent i).2⟩

theorem edge (e : Bond n) : |diff (shape n) e| ≤ spacing n := by
  have h (i : Axis n) : |ramp i| ≤ 1 := by
    rw [abs_of_nonneg (interval i).1]
    exact (interval i).2
  unfold diff nextSite neighbor shape
  split
  · simp only [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h _)).trans (lipschitz _)
  · simp only [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h _)).trans (lipschitz _)

def support (n : ℕ) : Finset (Axis n) := univ.filter (fun i => height i ≠ 0)
def region (n : ℕ) : Finset (Site n) := support n ×ˢ support n
def mark (n : ℕ) (i : Site n) : ℝ := if i ∈ region n then 1 else 0

theorem size (n : ℕ) : (support n).card ≤ 3*(n+1) := by
  let f (i : Axis n) :=
    if i.val < 2*(n+1) then i.val else i.val+3*(n+1)-(n+1)*(n+1)
  have h (i : Axis n) (hi : i ∈ support n) :
      i.val < 2*(n+1) ∨ (n+1)*(n+1) < i.val+(n+1) := by
    have z : height i ≠ 0 := (Finset.mem_filter.mp hi).2
    unfold height at z
    omega
  rw [← card_range (3*(n+1))]
  refine card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have := h i hi
    rw [mem_coe,mem_range]
    unfold f
    split <;> omega
  · intro i hi j hj he
    have a := h i hi
    have b := h j hj
    apply Fin.ext
    unfold f at he
    split_ifs at he <;> omega

theorem area (n : ℕ) : spacing n ^ 2 * (∑ i, mark n i) ≤ 9 := by
  unfold mark
  rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,region,Finset.card_product]
  have h : ((support n).card:ℝ) ≤ 3*((n:ℝ)+1) := by exact_mod_cast size n
  push_cast
  unfold spacing
  field_simp
  nlinarith [(show (0:ℝ) ≤ (support n).card by positivity)]

theorem outside (i : Site n) (hi : i ∉ region n) : shape n i = 0 := by
  simp only [region,mem_product,support,mem_filter,mem_univ,true_and] at hi
  by_cases a : height i.1 = 0
  · simp [shape,ramp,a]
  · have b : height i.2 = 0 := by by_contra u; exact hi ⟨a,u⟩
    simp [shape,ramp,b]

theorem mass_bound (n : ℕ) : spacing n ^ 2 * (∑ i, shape n i * shape n i) ≤ 9 := by
  apply le_trans _ (area n)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (sq_nonneg _)
  by_cases hi : i ∈ region n
  · rw [mark,ite_eq_left hi,← sq,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (bounded i)
  · simp [outside i hi,mark,hi]

theorem kinetic (n : ℕ) :
    (∑ e, diff (shape n) e * diff (shape n) e) ≤ 36 := by
  have h (e : Bond n) : diff (shape n) e * diff (shape n) e ≤
      spacing n ^ 2 * (mark n (nextSite e) + mark n e.1) := by
    by_cases a : nextSite e ∉ region n ∧ e.1 ∉ region n
    · simp [diff,outside _ a.1,outside _ a.2,mark,a.1,a.2]
    rw [← sq,← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (edge e) _).trans
    apply le_mul_of_one_le_right (sq_nonneg _)
    unfold mark
    split_ifs <;> norm_num
    tauto
  refine (sum_le_sum (s := univ) fun e _ => h e).trans ?_
  rw [← mul_sum,UniformGreen.count]
  linarith only [area n]
open Matrix in
theorem variance (n : ℕ) : Var[probe n 1 (shape n); law n 1] ≤ 45 := by
  let f := shape n
  let P := probe n 1 f
  have b : Var[P; law n 1] = f ⬝ᵥ (precision n 1 *ᵥ f) := by
    rw [← covariance_self P.measurable.aemeasurable,← pairing (by norm_num) f P]
    change (∑ i, (f ᵥ* precision n 1) i • EuclideanSpace.proj i) (vector f) = _
    rw [_root_.sum_apply,Matrix.dotProduct_mulVec]
    rfl
  rw [show Var[probe n 1 (shape n); law n 1] = _ from b,
    precision,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial,vecMul_transpose,
    gradient_eq,one_mul]
  exact (add_le_add (mass_bound n) (kinetic n)).trans (by norm_num)

end
end Theory.PlateauProbe

/-!
# A non-Gaussian Euclidean moment state with a localized interaction

The mesh goes to zero and the surrounding torus grows. The interaction occupies a unit
square and its time reflection. One and the same limit defines the
expectations of all products of uniformly bounded-variance probes.
-/
namespace Theory.LocalFieldState
open MeasureTheory ProbabilityTheory StableTilt Real Filter Topology
open QuarticGibbs QuarticLattice BoundedInteraction NelsonStability SchwingerLimit
noncomputable section

abbrev Family := ∀ n : ℕ, Space n → ℝ
def free (n : ℕ) := law n 1
instance (n : ℕ) : IsGaussian (free n) := by unfold free; infer_instance

/-- Cutoff observables with every free even moment bounded uniformly. -/
structure Good (F : Family) : Prop where
  obs : ∀ n, Observable (free n) (F n)
  moments : ∀ k : ℕ, ∃ B : ℝ, ∀ n, (∫ x, (F n x ^ k)^2 ∂free n) ≤ B

theorem add_pow_sq_le {a b : ℝ} (k : ℕ) :
    ((a+b)^k)^2 ≤ (2^k:ℝ)^2 * ((a^k)^2 + (b^k)^2) := by
  have e : |a+b| ≤ 2 * max |a| |b| := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  rw [← sq_abs,abs_pow]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) e k) 2).trans
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h,← abs_pow,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,← abs_pow,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem sub_pow_sq_le {a b : ℝ} (k : ℕ) :
    ((a-b)^k)^2 ≤ (2^k:ℝ)^2 * ((a^k)^2 + (b^k)^2) := by
  have h := add_pow_sq_le (a := a) (b := -b) k
  rw [← sq_abs ((-b)^k), abs_pow, abs_neg, ← abs_pow, sq_abs] at h
  rw [sub_eq_add_neg]
  exact h

namespace Good
variable {F G : Family}

theorem const (a : ℝ) : Good (fun _ _ => a) := by
  exact ⟨fun _ => Observable.const _ _,fun k => ⟨(a^k)^2,fun n => by simp⟩⟩

theorem add (f : Good F) (g : Good G) : Good (F+G) := by
  refine ⟨fun n => (f.obs n).add (g.obs n),fun k => ?_⟩
  obtain ⟨A,u⟩ := f.moments k
  obtain ⟨B,v⟩ := g.moments k
  refine ⟨(2^k:ℝ)^2 * (A+B),fun n => ?_⟩
  have a := (((f.obs n).pow k).pow 2).int
  have b := (((g.obs n).pow k).pow 2).int
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (u n) (v n)) (sq_nonneg _))
  rw [← integral_add a b,← integral_const_mul]
  exact integral_mono ((((f.obs n).add (g.obs n)).pow k).pow 2).int
    ((a.add b).const_mul _) (fun _ => add_pow_sq_le k)

theorem mul (f : Good F) (g : Good G) : Good (F*G) := by
  refine ⟨fun n => (f.obs n).mul (g.obs n),fun k => ?_⟩
  obtain ⟨A,u⟩ := f.moments (k*2)
  obtain ⟨B,v⟩ := g.moments (k*2)
  refine ⟨A+B,fun n => ?_⟩
  have a := (((f.obs n).pow (k*2)).pow 2).int
  have b := (((g.obs n).pow (k*2)).pow 2).int
  apply le_trans _ (add_le_add (u n) (v n))
  rw [← integral_add a b]
  refine integral_mono ((((f.obs n).mul (g.obs n)).pow k).pow 2).int (a.add b) ?_
  intro x
  change ((F n x * G n x)^k)^2 ≤ _
  simp only [mul_pow,pow_mul]
  nlinarith only [sq_nonneg ((F n x^k)^2 - (G n x^k)^2),sq_nonneg ((F n x^k)^2),
    sq_nonneg ((G n x^k)^2)]

end Good

def observables : Subalgebra ℝ Family where
  carrier := {F | Good F}
  add_mem' := Good.add
  mul_mem' := Good.mul
  algebraMap_mem' r := Good.const r

theorem gaussian (Y : ∀ n, StrongDual ℝ (Space n)) {B : ℝ}
    (h : ∀ n, Var[Y n; free n] ≤ B) : Good (fun n => Y n) := by
  refine ⟨fun n => dual (free n) _,fun k => ?_⟩
  let c := ((k*2).factorial:ℝ)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c * (exp (B/2) + exp (B/2)),fun n => ?_⟩
  have z : GaussianVertex.Centered (free n) := QuarticLattice.centered n 1
  have p := GaussianDisplacement.integrable z (Y n) 1
  have q := GaussianDisplacement.integrable z (Y n) (-1)
  have m (s : ℝ) (hs : s^2 = 1) : mgf (Y n) (free n) s ≤ exp (B/2) := by
    rw [GaussianDisplacement.moment z,hs,mul_one]
    exact exp_le_exp.mpr (by linarith only [h n])
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (m 1 (by norm_num)) (m (-1) (by norm_num))) hc.le)
  rw [mgf,mgf,← integral_add p q,← integral_const_mul]
  refine integral_mono ((((dual (free n) (Y n)).pow k).pow 2).int) ((p.add q).const_mul c) ?_
  intro x
  change (Y n x ^ k)^2 ≤ c * (exp (1*Y n x) + exp (-1*Y n x))
  rw [one_mul,neg_one_mul,mul_comm c,← div_le_iff₀ hc,← sq_abs,abs_pow,← pow_mul]
  apply (pow_div_factorial_le_exp _ (abs_nonneg _) (k*2)).trans
  rcases le_total 0 (Y n x) with a|a
  · rw [abs_of_nonneg a]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos a]
    exact le_add_of_nonneg_left (exp_pos _).le

def sample : observables :=
  ⟨_,gaussian (fun n => probe n 1 (PlateauProbe.shape n)) PlateauProbe.variance⟩

open TorusReflection (flip)
def patch (n : ℕ) (i : Site n) := max (tile n i) (tile n (flip n i))

theorem area (n : ℕ) : WickTail.Local (patch n) 2 := by
  refine ⟨fun i => ((unit n).nonneg i).trans (le_max_left _ _),
    fun i => max_le ((unit n).cell _) ((unit n).cell _),?_⟩
  have h : ∀ i, patch n i ≤ tile n i + tile n (flip n i) := fun i =>
    max_le (le_add_of_nonneg_right ((unit n).nonneg _)) (le_add_of_nonneg_left ((unit n).nonneg _))
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i) ?_
  rw [Finset.sum_add_distrib,Equiv.sum_comp (flip n) (tile n),BoundedInteraction.area]
  norm_num

theorem signal (n : ℕ) : 1 ≤ ∑ i, patch n i * PlateauProbe.shape n i ^ 4 := by
  rw [← BoundedInteraction.area n]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Finset.univ.map (square n)
  · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
    exact (show tile n _ ≤ patch n (square n k) from le_max_left _ _).trans
      (le_mul_of_one_le_right ((area n).nonneg _) (one_le_pow₀ (PlateauProbe.plateau n k)))
  · rw [show tile n i = 0 by simp [tile,hi]]
    exact mul_nonneg ((area n).nonneg i) (by positivity)

def model (n : ℕ) : Grid (free n) (Site n) :=
  localGrid 1 (patch n) (area n).nonneg

def eval (t : ℝ) (F : observables) (n : ℕ) :=
  mean (free n) (model n).action (F.val n) t

end
end Theory.LocalFieldState

/-!
# Reflection positivity of the localized moment state

Split the action between a region and its time reflection. The
fixed rows contribute half to each factor, including sites common
to the two squares. Apply free reflection positivity to the damped
positive-time test before taking the common limit.
-/
namespace Theory.MirrorState
open MeasureTheory ProbabilityTheory StableTilt Real Filter Topology
open QuarticGibbs QuarticLattice LocalFieldState TorusReflection QuarticReflection
open SchwingerLimit
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {t : ℝ}

def term (i : Site n) (y : ℝ) :=
  patch n i * GaussianVertex.wick ((precision n 1)⁻¹ i i) y

def half (b : Wall n → ℝ) (v : Half n → ℝ) :=
  (∑ i : Half n, term i.val (v i)) + (∑ j : Wall n, term j.val (b j))/2

theorem factor (x : Space n) :
    (model n).action x = half (wall x) (plus x) + half (wall x) (minus x) := by
  have v (i : Site n) : Var[(model n).field i; free n] = (precision n 1)⁻¹ i i :=
    variance_eval_multivariateGaussian (QuarticLattice.positive n zero_lt_one).inv.posSemidef i
  have e (i : Site n) : (model n).w i * (model n).vertex i x = term i (x i) := by
    rw [Grid.vertex,v]
    rfl
  have a (i : Half n) : term (other i) (x (other i)) = term i.val (minus x i) := by
    unfold term minus other patch
    rw [mirror zero_lt_one,twice,max_comm]
  unfold Grid.action half
  simp_rw [e]
  rw [TorusReflection.partition]
  simp_rw [a]
  unfold plus wall
  ring

abbrev TestR (n : ℕ) := (Wall n → ℝ) × (Half n → ℝ) → ℝ

def pair (F : TestR n) (x : Space n) := F (wall x,plus x) * F (wall x,minus x)

def damped (t : ℝ) (F : TestR n) : Test n :=
  fun p => (F p * exp (-t * half p.1 p.2) : ℝ)

theorem product (t : ℝ) (F : TestR n) (x : Space n) :
    insertion (damped t F) x =
      ((pair F x * exp (-t * (model n).action x) : ℝ) : ℂ) := by
  unfold insertion damped pair
  rw [factor,mul_add,exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem finite (h : Even ((n+1)*(n+1))) (ht : 0 ≤ t) (F : TestR n)
    (hf : Measurable F) (hi : Observable (free n) (pair F)) :
    0 ≤ mean (free n) (model n).action (pair F) t := by
  have hm : Measurable (damped t F) := by
    unfold TestR at F
    unfold damped half term GaussianVertex.wick
    fun_prop
  have ha := (model n).stable.weighted hi ht
  have k : Integrable (insertion (damped t F)) (law n 1) := by
    rw [show insertion (damped t F) = _ from funext (product t F)]
    exact ha.ofReal
  have z := QuarticReflection.reflection zero_lt_one h (le_refl 0) _ hm k
  unfold form at z
  simp only [product,neg_zero,zero_mul,exp_zero,Complex.ofReal_one,mul_one,
    integral_complex_ofReal,Complex.ofReal_re,raw,integral_const,probReal_univ,one_smul,div_one] at z
  exact div_nonneg z ((model n).stable.partition ht).le

end
end Theory.MirrorState

/-!
# The quartic weight in the limiting algebra

All moments of the action and of each nonnegative-coupling Boltzmann
factor are bounded in the free state. Consequently the limiting state
is exactly the normalized tilt of the common free limit.
-/
namespace Theory.LocalDensity
open MeasureTheory ProbabilityTheory StableTilt Real Filter Topology
open QuarticGibbs QuarticLattice LocalFieldState NelsonStability SchwingerLimit
noncomputable section

def interaction : observables := by
  refine ⟨fun n => (model n).action,?_,?_⟩
  · exact fun n => (model n).stable.toObservable
  intro k
  cases k with
  | zero => exact ⟨1,fun n => by simp⟩
  | succ p =>
    refine ⟨LocalWickMoments.momentBound 2 1 3 p,fun n => ?_⟩
    have a (i) : |patch n i| ≤ 1 * patch n i := by
      rw [abs_of_nonneg ((area n).nonneg i),one_mul]
    have e := LocalWickMoments.free (m := 1) le_rfl (area n) zero_le_one a 3 p
    unfold model free
    rw [action le_rfl]
    simpa only [WickEnergy.X,← pow_mul,mul_comm 2 (p+1)] using e

end
end Theory.LocalDensity
