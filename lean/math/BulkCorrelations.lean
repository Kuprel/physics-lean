import math.PolynomialComparison
import math.SmearFourth

/-!
# Moment domination and clustering for arbitrary powers

At finite cutoff the covariance of any two powers of nonnegative
smearings is bounded by a constant times the covariance of the two
linear fields. The constant uses only upper bounds on the two variances.
-/
namespace Theory.PowerClustering
open QuarticLattice StableTilt PolynomialGriffiths PolynomialComparison
open QuadraticTilt Finset
noncomputable section
variable {n : ℕ} (P : Model n) {r f g : Site n → ℝ} {K : ℝ}

/-- Gaussian recursion including the vanishing odd moments. -/
def gauss (K : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k+2 => (k+1:ℝ)*gauss K k*K

theorem gpos (h : 0 ≤ K) (k : ℕ) : 0 ≤ gauss K k := by
  induction k using Nat.twoStepInduction with
  | zero => exact zero_le_one
  | one => exact le_rfl
  | more k u _ => rw [gauss]; positivity

theorem moments (hf : 0 ≤ f) (b : form P f f ≤ K) (k : ℕ) (hr : 0 ≤ r) :
    A P r (fun x => X f x ^ k) ≤ gauss K k := by
  have p := (form_pos P hf hf).trans b
  induction k using Nat.twoStepInduction generalizing r with
  | zero => simp only [pow_zero,const P hr,gauss,le_refl]
  | one =>
    have a := weighted P (one P) (zero P) (zero P).poly (b := 0) le_rfl
      (fun i s hs => by simp [const P hs]) hf hr
    simpa only [pow_one,gauss,const P hr,mul_one,mul_zero,sub_zero,form,Pi.zero_apply,sum_const_zero]
      using a
  | more k u _ =>
    let C := (k+1:ℝ)*gauss K k
    have d : 0 ≤ C := mul_nonneg (by positivity) (gpos p k)
    have a := weighted P (power P hf (k+1)) (zero P) (zero P).poly (b := fun i => C*f i)
      (fun i => mul_nonneg d (hf i)) (fun i s hs => by
        simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,const P hs,mul_zero,sub_zero]
        rw [scale]
        unfold C
        rw [mul_right_comm _ (gauss K k)]
        exact mul_le_mul_of_nonneg_left (u hs) (mul_nonneg (by positivity) (hf i))) hf hr
    rw [form_scale,const P hr,mul_zero,sub_zero] at a
    simp_rw [pow_succ' (X f _) (k+1)]
    rw [gauss]
    exact a.trans (mul_le_mul_of_nonneg_left b d)

theorem mixed (hf : 0 ≤ f) (hg : 0 ≤ g) (bf : form P f f ≤ K) (bg : form P g g ≤ K)
    (k l : ℕ) (hr : 0 ≤ r) :
    A P r (fun x => X f x ^ k * X g x ^ l) ≤ gauss K (k*2) + gauss K (l*2) := by
  have u := (power P hf (k*2)).poly.cone.obs
  have v := (power P hg (l*2)).poly.cone.obs
  have w := ((power P hf k).poly.mul (power P hg l).poly).cone.obs
  refine le_trans ?_ (add_le_add (moments P hf bf _ hr) (moments P hg bg _ hr))
  rw [← add P hr u v]
  apply HermiteResponse.mono (P.stable hr) zero_le_one w (u.add v)
  intro x
  rw [pow_mul,pow_mul]
  linarith only [sq_nonneg (X f x^k - X g x^l),sq_nonneg (X f x^k),sq_nonneg (X g x^l)]

def coeff (K : ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => l*(gauss K 0 + gauss K ((l-1)*2))
  | k+2 => (k+1:ℝ)*coeff K l k*K + l*(gauss K ((k+1)*2) + gauss K ((l-1)*2))

theorem coeff_pos (h : 0 ≤ K) (l k : ℕ) : 0 ≤ coeff K l k := by
  have a := gpos h
  induction k using Nat.twoStepInduction with
  | zero => exact le_rfl
  | one => exact mul_nonneg (by positivity) (add_nonneg (a _) (a _))
  | more k u _ =>
    rw [coeff]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (add_nonneg (a _) (a _)))

def corr (r f g : Site n → ℝ) (k l : ℕ) :=
  A P r (fun x => X f x^k * X g x^l) -
    A P r (fun x => X f x^k)*A P r (fun x => X g x^l)

theorem form_add (f b c : Site n → ℝ) :
    form P f (fun i => b i + c i) = form P f b + form P f c := by
  simp only [form,mul_add,sum_add_distrib]

theorem step (hf : 0 ≤ f) (hg : 0 ≤ g) (bf : form P f f ≤ K) (bg : form P g g ≤ K)
    (k l : ℕ) (hr : 0 ≤ r)
    (ind : ∀ s, 0 ≤ s → corr P s f g (k-1) l ≤ coeff K l (k-1)*form P f g) :
    corr P r f g (k+1) l ≤ coeff K l (k+1)*form P f g := by
  let Y := fun x => X g x^l
  let C := (k:ℝ)*(coeff K l (k-1)*form P f g)
  let B := (l:ℝ)*(gauss K (k*2)+gauss K ((l-1)*2))
  let b := fun i => C*f i + B*g i
  have p := (form_pos P hf hf).trans bf
  have a := form_pos P hf hg
  have u : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (coeff_pos p _ _) a)
  have v : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (add_nonneg (gpos p _) (gpos p _))
  have w := power P hf k
  have y := power P hg l
  have j := w.mul y
  have o : 0 ≤ b := fun i => add_nonneg (mul_nonneg u (hf i)) (mul_nonneg v (hg i))
  have source (i : Site n) (s : Site n → ℝ) (hs : 0 ≤ s) :
      A P s (fun x => k*f i*X f x^(k-1)*X g x^l + X f x^k*(l*g i*X g x^(l-1))) -
      A P s (fun x => k*f i*X f x^(k-1))*A P s Y ≤ b i := by
    rw [add P hs (((w.grad i).mul (y.test i)).obs) (((w.test i).mul (y.grad i)).obs)]
    simp_rw [mul_assoc ((k:ℝ)*f i),mul_left_comm (X f _ ^ k) ((l:ℝ)*g i),scale]
    have z := mul_le_mul_of_nonneg_left (ind s hs)
      (mul_nonneg (Nat.cast_nonneg k) (hf i))
    have d := mul_le_mul_of_nonneg_left (mixed P hf hg bf bg k (l-1) hs)
      (mul_nonneg (Nat.cast_nonneg l) (hg i))
    unfold b C B Y
    unfold corr at z
    linarith only [z,d]
  have e := weighted P j w y.poly o source hf hr
  unfold b at e
  rw [form_add,form_scale,form_scale] at e
  unfold corr
  simp_rw [pow_succ' (X f _) k,mul_assoc (X f _)]
  refine e.trans ((add_le_add_left (mul_le_mul_of_nonneg_left bf u) _).trans_eq ?_)
  unfold C B
  cases k with
  | zero => simp [coeff]
  | succ k => rw [coeff,Nat.add_sub_cancel,Nat.cast_succ]; ring

theorem base (hr : 0 ≤ r) (f g : Site n → ℝ) (l : ℕ) : corr P r f g 0 l = 0 := by
  simp [corr,const P hr]

theorem cluster (hf : 0 ≤ f) (hg : 0 ≤ g) (bf : form P f f ≤ K) (bg : form P g g ≤ K)
    (k l : ℕ) (hr : 0 ≤ r) : corr P r f g k l ≤ coeff K l k * form P f g := by
  induction k using Nat.twoStepInduction generalizing r with
  | zero => simp [base P hr,coeff]
  | one =>
    apply step P hf hg bf bg 0 l hr
    intro s hs; simp [base P hs,coeff]
  | more k u _ =>
    apply step P hf hg bf bg (k+1) l hr
    intro s hs
    rw [Nat.add_sub_cancel]
    exact u hs

theorem positive (hf : 0 ≤ f) (hg : 0 ≤ g) (k l : ℕ) (hr : 0 ≤ r) :
    0 ≤ corr P r f g k l :=
  sub_nonneg.mpr (cov P hr (power P hf k).poly (power P hg l).poly)

end
end Theory.PowerClustering

/-!
# Uniform bulk estimates on test functions

A lattice smearing carries its cell area in its coefficients. Bounded
densities of bounded L¹ norm include fixed smooth compactly supported
profiles and all their translates. The estimates allow powers of any
degree at either end.
-/
namespace Theory.BulkCorrelations
open QuarticLattice MassiveGreen StableTilt PolynomialComparison QuadraticTilt
open Real Finset PowerClustering
open SmearFourth (E)
noncomputable section
variable {n : ℕ} {t M R : ℝ} {f g : Site n → ℝ}

structure Sample (M : ℝ) (f : Site n → ℝ) : Prop where
  pos : 0 ≤ f
  cell : ∀ i, f i ≤ M*spacing n^2
  total : ∑ i, f i ≤ M

theorem Sample.nn (h : Sample M f) : 0 ≤ M :=
  (sum_nonneg (fun i _ => h.pos i)).trans h.total

theorem smooth (n : ℕ) : Sample 9 (PositiveSmear.f n) := by
  refine ⟨PositiveSmear.hp,fun i => (PositiveSmear.le i).trans ?_,PositiveSmear.total n⟩
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

def Apart (R : ℝ) (f g : Site n → ℝ) : Prop :=
  ∀ i j, f i ≠ 0 → g j ≠ 0 → R ≤ ScaledGreen.time i j

def covariance (t : ℝ) (f g : Site n → ℝ) (k l : ℕ) :=
  E t (fun x => X f x^k*X g x^l) - E t (fun x => X f x^k)*E t (fun x => X g x^l)

end
end Theory.BulkCorrelations
