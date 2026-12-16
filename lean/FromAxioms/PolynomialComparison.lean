import FromAxioms.LatticeSkeleton
import FromAxioms.SkeletonRemainder

/-!
# Griffiths inequalities for the positive polynomial cone

This version applies to arbitrarily many insertions. A sign character
controls one monomial. Addition and multiplication extend the argument
to nonnegative linear combinations, including powers of smeared fields.
-/
namespace FromAxioms.PolynomialGriffiths
open QuarticLattice QuarticGibbs SecondGriffiths StableTilt Real MeasureTheory
open SpinSigns (Flips turn bit)
noncomputable section
variable {n : ℕ} {m : ℝ} {F G : Space n → ℝ}

/-- A single sign character on the orthants. -/
structure Character (m : ℝ) (F : Space n → ℝ) : Prop where
  obs : Observable (law n m) F
  pos : ∀ x : Space n, (∀ i, 0 ≤ x i) → 0 ≤ F x
  sign : ∃ χ : Flips (Site n) → ℝ, (∀ s u, χ (s+u) = χ s * χ u) ∧
    ∀ s x, F (turn s x) = F x * χ s

theorem Character.mul (h : Character m F) (k : Character m G) :
    Character m (fun x => F x*G x) := by
  obtain ⟨a,b,c⟩ := h.sign
  obtain ⟨d,e,f⟩ := k.sign
  refine ⟨h.obs.mul k.obs,fun x p => mul_nonneg (h.pos x p) (k.pos x p),
    fun s => a s*d s,fun s t => ?_,fun s x => ?_⟩
  · simp only [b,e]; ring
  rw [c,f]; ring

inductive Cone (m : ℝ) : (Space n → ℝ) → Prop where
  | atom {f} : Character m f → Cone m f
  | add {f g} : Cone m f → Cone m g → Cone m (fun x => f x+g x)

namespace Cone
theorem obs (h : Cone m F) : Observable (law n m) F := by
  induction h with
  | atom a => exact a.obs
  | add _ _ a b => exact a.add b

theorem const (m : ℝ) {v : ℝ} (h : 0 ≤ v) : Cone m (fun _ : Space n => v) :=
  atom ⟨Observable.const _ _,fun _ _ => h, fun _ => 1,by simp,by simp⟩

theorem coord (m : ℝ) (i : Site n) : Cone m (fun x : Space n => x i) :=
  atom ⟨dual _ ((grid n m).field i),fun _ h => h i,fun s => bit (s i),
    fun _ _ => SpinSigns.pair _ _,fun _ _ => mul_comm _ _⟩

theorem mul (h : Cone m F) (k : Cone m G) : Cone m (fun x => F x*G x) := by
  induction h with
  | add _ _ a b => simp_rw [add_mul]; exact a.add b
  | atom a =>
    induction k with
    | add _ _ u v => simp_rw [mul_add]; exact u.add v
    | atom b => exact atom (a.mul b)

theorem pow (h : Cone m F) (k : ℕ) : Cone m (fun x => F x^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _ zero_le_one
  | succ k u => simp_rw [pow_succ]; exact u.mul h

theorem sum {I : Type} (s : Finset I) {g : I → Space n → ℝ} (h : ∀ i, Cone m (g i)) :
    Cone m (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _ le_rfl
  | @insert i s p a => simp_rw [Finset.sum_insert p]; exact (h i).add a

theorem first (hm : 0 < m) {V : Space n → ℝ} (v : Stable (law n m) V)
    (s : Sitewise V) (h : Cone m F) : 0 ≤ mean (law n m) V F 1 := by
  induction h with
  | atom a =>
    obtain ⟨χ,b,d⟩ := a.sign
    apply LatticeGriffiths.first hm zero_le_one v _ a.obs a.pos χ b d
    intro u x
    obtain ⟨g,p,q⟩ := s
    rw [q,q]
    apply Finset.sum_congr rfl
    intro i _
    simp only [turn,WithLp.ofLp_toLp]
    rcases SpinSigns.both (u i) with e|e <;> simp [e,p]
  | add a b x y => rw [HermiteResponse.add v zero_le_one a.obs b.obs]; exact add_nonneg x y

theorem sign (hm : 0 < m) (f : Cone m F) {H : Space n → ℝ} (c : Continuous H)
    (hp : ∀ x, 0 ≤ H x) {B : ℝ} (b : ∀ x, H x ≤ B)
    (h : ∀ s x, H (turn s x) = H x) :
    0 ≤ ∫ x, F x * H x ∂law n m := by
  have o : Cone m H := atom ⟨⟨c,fun _ _ => MemLp.of_bound c.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by rw [norm_of_nonneg (hp x)]; exact b x)⟩,
    fun x _ => hp x,fun _ => 1,by simp,by simp [h]⟩
  have v : Stable (law n m) (fun _ => 0) :=
    ⟨Observable.const _ _,0,le_rfl,fun _ => by simp⟩
  have a := first hm v ⟨fun _ _ => 0,by simp,by simp⟩ (f.mul o)
  simpa only [mean,raw,mul_zero,exp_zero,mul_one,integral_const,probReal_univ,one_smul,div_one]
    using a
end Cone

inductive Tensor (m : ℝ) : (Space n × Space n → ℝ) → Prop where
  | pure {f g} : Cone m f → Cone m g → Tensor m (fun z => f z.1*g z.2)
  | add {f g} : Tensor m f → Tensor m g → Tensor m (fun z => f z+g z)

theorem Tensor.mul {A B : Space n × Space n → ℝ} (h : Tensor m A) (k : Tensor m B) :
    Tensor m (fun z => A z * B z) := by
  induction h with
  | add _ _ a b => simp_rw [add_mul]; exact a.add b
  | pure a b =>
    induction k with
    | add _ _ u v => simp_rw [mul_add]; exact u.add v
    | pure c d =>
      conv => arg 2; ext z; rw [mul_mul_mul_comm]
      exact pure (a.mul c) (b.mul d)

theorem pair_pos {K : Space n × Space n → ℝ} (hm : 0 < m) (g : EvenWeight n K)
    (u : Cone m F) (v : Cone m G) :
    Integrable (fun z => F z.1 * G z.2 * K z) ((law n m).prod (law n m)) ∧
    0 ≤ ∫ z, F z.1 * G z.2 * K z ∂(law n m).prod (law n m) := by
  let H (x : Space n) := ∫ y, G y * K (x,y) ∂law n m
  obtain ⟨B,hb,hB⟩ := g.bound
  have b (x y) : ‖G y * K (x,y)‖ ≤ ‖G y‖ * B := by
    rw [norm_mul,norm_of_nonneg (g.pos _)]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hc := g.cont
  have p := v.obs.cont
  have h : Continuous H := by
    apply continuous_of_dominated (bound := fun y => ‖G y‖ * B)
    · intro x
      exact (p.mul (hc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact fun x => Filter.Eventually.of_forall (b x)
    · exact v.obs.int.norm.mul_const _
    · exact Filter.Eventually.of_forall fun y =>
        continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))
  have a (x) : 0 ≤ H x := Cone.sign hm v
    (show Continuous fun y => K (x,y) from hc.comp (continuous_const.prodMk continuous_id))
    (fun _ => g.pos _) (fun _ => hB _) (fun s y => g.right s x y)
  have d (x) : H x ≤ ∫ y, ‖G y‖ * B ∂law n m :=
    (le_abs_self _).trans (norm_integral_le_of_norm_le (v.obs.int.norm.mul_const _)
      (Filter.Eventually.of_forall (b x)))
  have r (s x) : H (turn s x) = H x := by simp only [H,g.left]
  have z : Integrable (fun z => F z.1 * G z.2 * K z) ((law n m).prod (law n m)) :=
    (u.obs.int.mul_prod v.obs.int).mul_bdd (c := B)
      g.cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
        rw [norm_of_nonneg (g.pos z)]; exact hB z)
  refine ⟨z,?_⟩
  rw [integral_prod _ z]
  simp only [mul_assoc,integral_const_mul]
  exact Cone.sign hm u h a d r

theorem Tensor.positive {K A : Space n × Space n → ℝ} (hm : 0 < m) (g : EvenWeight n K)
    (u : Tensor m A) :
    Integrable (fun z => A z*K z) ((law n m).prod (law n m)) ∧
    0 ≤ ∫ z, A z*K z ∂(law n m).prod (law n m) := by
  induction u with
  | pure f h => exact pair_pos hm g f h
  | add _ _ x y =>
    simp_rw [add_mul]
    exact ⟨x.1.fun_add y.1,by rw [integral_add x.1 y.1]; exact add_nonneg x.2 y.2⟩

theorem Tensor.const {v : ℝ} (m : ℝ) (p : 0 ≤ v) :
    Tensor m (fun _ : Space n × Space n => v) := by
  simpa only [mul_one] using (Tensor.pure (Cone.const (n := n) m p) (Cone.const m zero_le_one))

structure Poly (m : ℝ) (F : Space n → ℝ) : Prop where
  cone : Cone m F
  plus : Tensor m (fun z => F (rotate n z).1 + F (rotate n z).2)
  minus : Tensor m (fun z => F (rotate n z).1 - F (rotate n z).2)

namespace Poly
theorem const (m : ℝ) {v : ℝ} (p : 0 ≤ v) : Poly m (fun _ : Space n => v) :=
  ⟨Cone.const _ p,Tensor.const _ (add_nonneg p p),Tensor.const _ (sub_nonneg.mpr le_rfl)⟩

theorem coord (m : ℝ) (i : Site n) : Poly m (fun x : Space n => x i) := by
  have h := (Cone.const m (Real.sqrt_nonneg 2)).mul (Cone.coord m i)
  have a := Cone.const (n := n) m zero_le_one
  refine ⟨Cone.coord m i,?_,?_⟩
  · convert Tensor.pure a h using 1
    ext z
    simp only [rotate,ContinuousLinearMap.rotation_apply,sin_pi_div_four,cos_pi_div_four,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  convert Tensor.pure h a using 1
  ext z
  simp only [rotate,ContinuousLinearMap.rotation_apply,sin_pi_div_four,cos_pi_div_four,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem add (h : Poly m F) (k : Poly m G) : Poly m (fun x => F x+G x) := by
  refine ⟨h.cone.add k.cone,?_,?_⟩
  · convert h.plus.add k.plus using 1
    ext z; ring
  convert h.minus.add k.minus using 1
  ext z; ring

theorem mul (h : Poly m F) (k : Poly m G) : Poly m (fun x => F x*G x) := by
  have b := Tensor.const (n := n) m (show (0:ℝ) ≤ 1/2 by norm_num)
  refine ⟨h.cone.mul k.cone,?_,?_⟩
  · convert b.mul ((h.plus.mul k.plus).add (h.minus.mul k.minus)) using 1
    ext z; ring
  convert b.mul ((h.plus.mul k.minus).add (h.minus.mul k.plus)) using 1
  ext z; ring

theorem sum {I : Type} (s : Finset I) {g : I → Space n → ℝ} (h : ∀ i, Poly m (g i)) :
    Poly m (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _ le_rfl
  | @insert i s p a => simp_rw [Finset.sum_insert p]; exact (h i).add a

theorem pow (h : Poly m F) (k : ℕ) : Poly m (fun x => F x^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _ zero_le_one
  | succ k u => simp_rw [pow_succ]; exact u.mul h

theorem second (hm : 0 < m) {V : Space n → ℝ} (v : Stable (law n m) V)
    (s : Sitewise V) (h : Poly m F) (k : Poly m G) :
    mean (law n m) V F 1 * mean (law n m) V G 1 ≤
    mean (law n m) V (fun x => F x*G x) 1 := by
  apply covariance v h.cone.obs k.cone.obs
  have c : Continuous (contrast V F G) := by
    have := v.cont
    have := h.cone.obs.cont
    have := k.cone.obs.cont
    unfold contrast
    fun_prop
  have p := invariant (n := n) m
  have r := integral_map (μ := (law n m).prod (law n m)) p.measurable.aemeasurable
    c.aestronglyMeasurable
  rw [p.map_eq] at r
  rw [r]
  exact ((h.minus.mul k.minus).positive hm (even v s)).2
end Poly

end
end FromAxioms.PolynomialGriffiths

/-!
# Comparison with general polynomial insertions

The same field equation bounds both raw moments and covariances.
Subtract a product with one normalized expectation. Its mass derivative
has the favorable sign by the polynomial Griffiths inequality.
-/
namespace FromAxioms.PolynomialComparison
open QuarticLattice QuarticGibbs StableTilt SecondGriffiths PolynomialGriffiths
open QuadraticTilt SkeletonBound MassComparison LatticeSkeleton GibbsShift
open Finset MeasureTheory
noncomputable section
variable {n : ℕ} (P : Model n) {r : Site n → ℝ} {F G H : Space n → ℝ}

def A (r : Site n → ℝ) (F : Space n → ℝ) := P.E r F / P.Z r

theorem norm (hr : 0 ≤ r) (F : Space n → ℝ) : P.E r F = P.Z r * A P r F := by
  rw [A,mul_div_cancel₀ _ (P.pos hr).ne']

theorem pos (hr : 0 ≤ r) (h : Poly P.m F) : 0 ≤ A P r F :=
  h.cone.first P.hm (P.stable hr) (P.site _)

theorem cov (hr : 0 ≤ r) (h : Poly P.m F) (g : Poly P.m G) :
    A P r F * A P r G ≤ A P r (fun x => F x*G x) :=
  Poly.second P.hm (P.stable hr) (P.site _) h g

theorem const (hr : 0 ≤ r) (a : ℝ) : A P r (fun _ => a) = a :=
  HermiteResponse.const (P.stable hr) zero_le_one a

theorem scale (r : Site n → ℝ) (a : ℝ) (F : Space n → ℝ) :
    A P r (fun x => a*F x) = a*A P r F := by rw [A,A,P.scale,mul_div_assoc]

theorem add (hr : 0 ≤ r) (h : Observable (law n P.m) F) (g : Observable (law n P.m) G) :
    A P r (fun x => F x+G x) = A P r F + A P r G :=
  HermiteResponse.add (P.stable hr) zero_le_one h g

theorem continuous (h : Poly P.m F) : ContinuousOn (fun r => A P r F) (Set.Ici 0) :=
  (P.cont h.cone.obs).div (P.cont (Observable.const _ 1)) (fun _ hr => (P.pos hr).ne')

theorem falling (hr : 0 ≤ r) (h : Poly P.m F) (i : Site n) :
    ∃ d, Step r i (fun s => A P s F) d ∧ d ≤ 0 := by
  let G := pair i i
  have g : Poly P.m G := (Poly.coord _ i).mul (Poly.coord _ i)
  have z : Step r i P.Z (-P.E r G) := by
    have k := P.derivative hr (Observable.const _ 1) i
    simp only [one_mul] at k
    exact k
  have q := P.derivative hr h.cone.obs i
  have k := HasDerivWithinAt.div q z (by rw [base]; exact (P.pos hr).ne')
  rw [base] at k
  refine ⟨_,k,div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
  have u := cov P hr h g
  unfold A at u
  rw [div_mul_div_comm,le_div_iff₀ (P.pos hr),div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (P.pos hr) (P.pos hr))] at u
  unfold G at u
  apply le_of_mul_le_mul_right _ (P.pos hr)
  linarith only [u]

structure Jet (F : Space n → ℝ) (d : Site n → Space n → ℝ) : Prop where
  poly : Poly P.m F
  test : ∀ i, Test (law n P.m) (e i) F
  grad : ∀ i, Test (law n P.m) (e i) (d i)
  along : ∀ i, Along (e i) F (d i)

def moment (F : Space n → ℝ) : Field n := fun i r => P.E r (fun x => x i*F x)

theorem mcont (h : Poly P.m F) (i : Site n) : ContinuousOn (moment P F i) (Set.Ici 0) :=
  P.cont (((Poly.coord P.m i).mul h).cone.obs)

theorem mpos (hr : 0 ≤ r) (h : Poly P.m F) (i : Site n) : 0 ≤ moment P F i r := by
  unfold moment
  rw [norm P hr]
  exact mul_nonneg (P.pos hr).le (pos P hr ((Poly.coord _ i).mul h))

theorem cap (h : Poly P.m F) : ∃ M, ∀ i r, 0 ≤ r → moment P F i r ≤ M := by
  choose g k q using fun i => P.majorant (((Poly.coord P.m i).mul h).cone.obs)
  obtain ⟨M,b⟩ := (Set.finite_range (fun i => ∫ x, g i x ∂law n P.m)).bddAbove
  refine ⟨M,fun i r hr => le_trans ?_ (b ⟨i,rfl⟩)⟩
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le (k i)
    (Filter.Eventually.of_forall (q i r hr)))

variable {d g : Site n → Space n → ℝ}

def difference (F G H : Space n → ℝ) : Field n :=
  fun i r => moment P F i r - moment P G i r * A P r H

theorem compare (u : Jet P F d) (v : Jet P G g) (h : Poly P.m H)
    {b : Site n → ℝ} (hp : 0 ≤ b)
    (q : ∀ i s, 0 ≤ s → A P s (d i) - A P s (g i)*A P s H ≤ b i)
    (j : Site n) (hr : 0 ≤ r) :
    difference P F G H j r ≤ SkeletonRemainder.potential (system P) b j r := by
  let S := system P
  obtain ⟨M,t⟩ := cap P u.poly
  apply sub_nonpos.mp
  refine comparison (F := fun i s => difference P F G H i s -
    SkeletonRemainder.potential S b i s) P.hm S.coeff S.wick ?_ (M := M) ?_ ?_ j r hr
  · intro i
    exact ((mcont P u.poly i).sub ((mcont P v.poly i).mul (continuous P h))).sub
      (continuousOn_finsetSum _ fun z _ => (S.contQ i z).mul continuousOn_const)
  · intro i s hs
    have y : 0 ≤ SkeletonRemainder.potential S b i s :=
      sum_nonneg fun z _ => mul_nonneg (S.positive hs i z) (hp z)
    exact (sub_le_self _ y).trans ((sub_le_self _
      (mul_nonneg (mpos P hs v.poly i) (pos P hs h))).trans (t i s hs))
  intro i s hs
  obtain ⟨l,k,w⟩ := falling P hs h i
  have p : Acts P.m (a P) (c P) i s (moment P F) (P.E s (d i)) :=
    parts P hs i (u.test i) (u.grad i) (u.along i)
  have z : Acts P.m (a P) (c P) i s (moment P G) (P.E s (g i)) :=
    parts P hs i (v.test i) (v.grad i) (v.along i)
  refine ((p.sub (z.mul k)).sub (SkeletonRemainder.poisson S b i hs)).nonpos ?_
  change P.E s (d i) - (P.E s (g i)*A P s H - a P i*moment P G i s*l) - P.Z s*b i ≤ 0
  rw [norm P hs (d i),norm P hs (g i)]
  have y : 0 ≤ a P i := S.coeff i
  linarith only [mul_le_mul_of_nonneg_left (q i s hs) (P.pos hs).le,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg y (mpos P hs v.poly i)) w]

def X (f : Site n → ℝ) (x : Space n) := ∑ i, f i * x i

def form (f b : Site n → ℝ) := ∑ i, f i * ∑ j, P.D i j 0 * b j

theorem smear (hr : 0 ≤ r) (f : Site n → ℝ) (h : Poly P.m F) :
    P.E r (fun x => X f x * F x) = ∑ i, f i * moment P F i r := by
  have k (x : Space n) : X f x * F x = ∑ i, f i * (x i * F x) := by
    simp only [X,sum_mul,mul_assoc]
  simp_rw [k]
  exact P.linear hr f (f := fun i x => x i * F x)
    (fun i => ((Poly.coord P.m i).mul h).cone.obs)

theorem weighted (u : Jet P F d) (v : Jet P G g) (h : Poly P.m H)
    {b : Site n → ℝ} (hp : 0 ≤ b)
    (q : ∀ i s, 0 ≤ s → A P s (d i) - A P s (g i)*A P s H ≤ b i)
    {f : Site n → ℝ} (hf : 0 ≤ f) (hr : 0 ≤ r) :
    A P r (fun x => X f x*F x) - A P r (fun x => X f x*G x)*A P r H ≤ form P f b := by
  apply le_of_mul_le_mul_left _ (P.pos hr)
  rw [mul_sub,← mul_assoc,← norm P hr,← norm P hr,smear P hr f u.poly,smear P hr f v.poly,
    sum_mul,← sum_sub_distrib,form,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_assoc,← mul_sub,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hf i)
  refine (compare P u v h hp q i hr).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  change P.Q i j r * b j ≤ _
  rw [P.norm hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (MassMonotonicity.decrease (system P) hr i j) (hp j))
    (P.pos hr).le

variable {P}
theorem Jet.mul (u : Jet P F d) (v : Jet P G g) :
    Jet P (fun x => F x*G x) (fun i x => d i x*G x+F x*g i x) :=
  ⟨u.poly.mul v.poly,fun i => (u.test i).mul (v.test i),
    fun i => ((u.grad i).mul (v.test i)).add ((u.test i).mul (v.grad i)),
    fun i x s => (u.along i x s).fun_mul (v.along i x s)⟩

variable (P)
theorem zero : Jet P (fun _ => 0) (fun _ _ => 0) :=
  ⟨PolynomialGriffiths.Poly.const _ le_rfl,fun _ => Test.const _ _ _,fun _ => Test.const _ _ _,
    fun _ _ s => hasDerivAt_const s _⟩

theorem one : Jet P (fun _ => 1) (fun _ _ => 0) :=
  ⟨PolynomialGriffiths.Poly.const _ zero_le_one,fun _ => Test.const _ _ _,fun _ => Test.const _ _ _,
    fun _ _ s => hasDerivAt_const s _⟩

theorem insertion {f : Site n → ℝ} (hf : 0 ≤ f) : Jet P (X f) (fun i _ => f i) := by
  refine ⟨Poly.sum _ (g := fun i x => f i*x i) (fun i =>
      (PolynomialGriffiths.Poly.const P.m (hf i)).mul (Poly.coord _ i)),?_,fun _ => Test.const _ _ _,?_⟩
  · intro i
    exact Test.sum (F := fun j (x : Space n) => f j * x j)
      (fun j => (Test.const _ _ _).mul (coord P i j))
  intro i x s
  have h (j : Site n) : HasDerivAt (fun y : ℝ => f j * (x + y • e i) j)
      (f j*δ i j) s := (direction ((grid n P.m).field j) (e i) x s).const_mul (f j)
  have t := HasDerivAt.fun_sum (A := fun j (y : ℝ) => f j * (x + y • e i) j)
    (fun j (_ : j ∈ univ) => h j)
  simp only [δ,Pi.single_apply,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true] at t
  exact t

theorem power {f : Site n → ℝ} (hf : 0 ≤ f) (k : ℕ) :
    Jet P (fun x => X f x^k) (fun i x => k*f i*X f x^(k-1)) := by
  have u := insertion P hf
  refine ⟨u.poly.pow k,fun i => (u.test i).pow k,
    fun i => (Test.const _ _ _).mul ((u.test i).pow (k-1)),?_⟩
  intro i x s
  convert (u.along i x s).fun_pow k using 1 <;> try rfl
  ring!

theorem form_scale (f g : Site n → ℝ) (v : ℝ) :
    form P f (fun j => v*g j) = v*form P f g := by
  unfold form
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem form_pos {f g : Site n → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ form P f g :=
  sum_nonneg fun i _ => mul_nonneg (hf i) (sum_nonneg fun j _ =>
    mul_nonneg (P.first le_rfl i j) (hg j))

end
end FromAxioms.PolynomialComparison
