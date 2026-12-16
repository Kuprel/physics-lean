import FromAxioms.PolynomialComparison
import FromAxioms.SmearFourth

/-!
# Moment domination and clustering for arbitrary powers

At finite cutoff the covariance of any two powers of nonnegative
smearings is bounded by a constant times the covariance of the two
linear fields. The constant uses only upper bounds on the two variances.
-/
namespace FromAxioms.PowerClustering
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
end FromAxioms.PowerClustering

/-!
# Uniform bulk estimates on test functions

A lattice smearing carries its cell area in its coefficients. Bounded
densities of bounded L¹ norm include fixed smooth compactly supported
profiles and all their translates. The estimates allow powers of any
degree at either end.
-/
namespace FromAxioms.BulkCorrelations
open QuarticLattice MassiveGreen StableTilt PolynomialComparison QuadraticTilt
open Real Finset PowerClustering
open SmearFourth (E Weak)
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

def model (n : ℕ) (ht : Weak t) : Model n :=
  ⟨1,t,PositiveSmear.w n,zero_lt_one,ht.1.le,PositiveSmear.wp⟩

theorem read (ht : Weak t) (F : Space n → ℝ) :
    A (model n ht) 0 F = E t F := LatticeSkeleton.original (model n ht) F

theorem pair (ht : Weak t) (i j : Site n) : (model n ht).D i j 0 = PositiveSmear.D t i j :=
  read ht (SecondGriffiths.pair i j)

theorem variance (ht : Weak t) (h : Sample M f) :
    form (model n ht) f f ≤ M*(M+M) := by
  have a (i : Site n) : ∑ j, (model n ht).D i j 0 * f j ≤ M+M := by
    have b := UniformClustering.trial le_rfl ht.1.le ht.2.1 (PositiveSmear.wp (n := n))
      (fun _ => le_rfl)
    have x (j : Site n) : (model n ht).D i j 0 * f j ≤
        M*spacing n^2 * green 1 i j + f j := by
      rw [pair]
      have q : TorusDecay.u i j ≤ 1 := exp_le_one_iff.mpr (by
        linarith only [TorusDecay.positive i j] : -TorusDecay.dist i j / 16 ≤ 0)
      have p : PositiveSmear.D t i j ≤ green 1 i j + 1 :=
        (b.upper i j).trans (add_le_add_right q _)
      linarith only [mul_le_mul_of_nonneg_right p (h.pos j),
        mul_le_mul_of_nonneg_left (h.cell j) (nonneg zero_lt_one i j)]
    have u := sum_le_sum (s := univ) (fun j _ => x j)
    have q := MassiveGreen.mass zero_lt_one i
    rw [one_mul] at q
    rw [sum_add_distrib,← mul_sum,mul_assoc,q,mul_one] at u
    exact u.trans (add_le_add_right h.total _)
  have q := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (a i) (h.pos i)
  rw [← sum_mul] at q
  exact q.trans (mul_le_mul_of_nonneg_right h.total (add_nonneg h.nn h.nn))

def Apart (R : ℝ) (f g : Site n → ℝ) : Prop :=
  ∀ i j, f i ≠ 0 → g j ≠ 0 → R ≤ ScaledGreen.time i j

theorem decay (ht : Weak t) (h : Sample M f) (u : Sample M g)
    (p : 1 ≤ R) (s : Apart R f g) :
    form (model n ht) f g ≤ M*(110657 * exp (-R/16)*M) := by
  let C := 110657 * exp (-R/16)
  have c : 0 ≤ C := by unfold C; positivity
  have y (i j : Site n) : f i*((model n ht).D i j 0*g j) ≤ f i*(C*g j) := by
    by_cases b : f i = 0
    · simp [b]
    by_cases d : g j = 0
    · simp [d]
    have e := s i j b d
    rw [pair]
    have q := UniformClustering.time le_rfl ht.1.le ht.2.1 PositiveSmear.wp
      (fun _ => le_rfl) i j (p.trans e)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (q.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [e])) (by norm_num)))
        (u.pos j)) (h.pos i)
  unfold form
  have v := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => y i j
  simp only [← mul_sum,← sum_mul] at v
  exact v.trans (mul_le_mul h.total (mul_le_mul_of_nonneg_left u.total c)
    (mul_nonneg c (sum_nonneg (fun i _ => u.pos i))) h.nn)

def covariance (t : ℝ) (f g : Site n → ℝ) (k l : ℕ) :=
  E t (fun x => X f x^k*X g x^l) - E t (fun x => X f x^k)*E t (fun x => X g x^l)

theorem powers (ht : Weak t) (h : Sample M f) (k : ℕ) :
    E t (fun x => X f x^k) ≤ gauss (M*(M+M)) k := by
  rw [← read ht]
  exact moments (model n ht) h.pos (variance ht h) k le_rfl

theorem uniform (ht : Weak t) (h : Sample M f) (u : Sample M g)
    (p : 1 ≤ R) (s : Apart R f g) (k l : ℕ) :
    0 ≤ covariance t f g k l ∧
    covariance t f g k l ≤ (coeff (M*(M+M)) l k * M^2 * 110657)*exp (-R/16) := by
  have q : covariance t f g k l = corr (model n ht) 0 f g k l := by
    simp only [covariance,corr,read ht]
  rw [q]
  refine ⟨PowerClustering.positive _ h.pos u.pos k l le_rfl,
    (cluster _ h.pos u.pos (variance ht h) (variance ht u) k l le_rfl).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (decay ht h u p s)
    (coeff_pos (mul_nonneg h.nn (add_nonneg h.nn h.nn)) l k)).trans_eq (by ring)

end
end FromAxioms.BulkCorrelations
