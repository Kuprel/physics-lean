import FromAxioms.GibbsShift

/-!
# A local expression for the interacting fourth cumulant

Integrate by parts along the covariance vector of a fixed observation X.
Only the first four directional derivatives of the interaction occur.
The fourth is constant for a quartic action. The first three involve the
field on the support of that vector. This avoids differentiating the
extensive interaction twice with respect to the coupling.
-/
namespace FromAxioms.HermiteResponse
open MeasureTheory ProbabilityTheory StableTilt GibbsShift GaussianVertex
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {V f g : E → ℝ} {t : ℝ}

theorem add (h : Stable μ V) (ht : 0 ≤ t) (hf : Observable μ f) (hg : Observable μ g) :
    mean μ V (fun x => f x + g x) t = mean μ V f t + mean μ V g t := by
  unfold mean raw
  simp_rw [add_mul]
  rw [integral_add (h.weighted hf ht) (h.weighted hg ht),add_div]

theorem sub (h : Stable μ V) (ht : 0 ≤ t) (hf : Observable μ f) (hg : Observable μ g) :
    mean μ V (fun x => f x - g x) t = mean μ V f t - mean μ V g t := by
  unfold mean raw
  simp_rw [sub_mul]
  rw [integral_sub (h.weighted hf ht) (h.weighted hg ht),sub_div]

omit [BorelSpace E] [IsGaussian μ] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem scale (a : ℝ) :
    mean μ V (fun x => a * f x) t = a * mean μ V f t := by
  unfold mean raw
  simp_rw [mul_assoc]
  rw [integral_const_mul,mul_div_assoc]

theorem const (h : Stable μ V) (ht : 0 ≤ t) (a : ℝ) :
    mean μ V (fun _ => a) t = a := by
  have p := (h.partition ht).ne'
  rw [show (fun _ : E => a) = (fun _ => a * (1:ℝ)) by simp,scale,mean,div_self p,mul_one]

theorem mono (h : Stable μ V) (ht : 0 ≤ t) (hf : Observable μ f) (hg : Observable μ g)
    (le : ∀ x, f x ≤ g x) : mean μ V f t ≤ mean μ V g t :=
  div_le_div_of_nonneg_right (integral_mono (h.weighted hf ht) (h.weighted hg ht)
    (fun x => mul_le_mul_of_nonneg_right (le x) (Real.exp_pos _).le)) (h.partition ht).le

/-- The first four derivatives of the action in the displacement direction. -/
structure Quartic (μ : Measure E) (v : E) (V A B C : E → ℝ) (D : ℝ) : Prop where
  stable : Stable μ V
  a : Test μ v A
  b : Test μ v B
  c : Test μ v C
  first : Along v V A
  second : Along v A B
  third : Along v B C
  fourth : Along v C (fun _ => D)

def residue (t a b c : ℝ) := 4*a*c + 3*b^2 - 6*t*a^2*b + t^2*a^4

def cost (a b c : ℝ) := 2 + 6*a^4 + 6*b^2 + 2*c^2

theorem estimate (ht : 0 ≤ t) (hl : t ≤ 1) (a b c : ℝ) :
    residue t a b c ≤ cost a b c := by
  have r := sq_nonneg (t*a^2+b)
  have s : t^2*a^4 ≤ a^4 :=
    mul_le_of_le_one_left (by positivity) (by nlinarith)
  unfold residue cost
  linarith only [s,r,sq_nonneg (a-c),sq_nonneg (a^2-1),sq_nonneg (a^2)]

private def aux (s t x a b c : ℝ) :=
  (x^3-3*s*x) - t*a*(x^2-s) + (t^2*a^2-t*b)*x +
    (-t*c + 3*t^2*a*b - t^3*a^3)

private def gradient (s t x a b c d : ℝ) :=
  3*x^2*s - 3*s*s - (t*b*(x^2-s)+t*a*(2*x*s)) +
    ((t^2*2*a*b-t*c)*x + (t^2*a^2-t*b)*s) +
    (-t*d + 3*t^2*(b*b+a*c) - t^3*3*a^2*b)

private theorem combine (s t x a b c d : ℝ) :
    x * aux s t x a b c - (gradient s t x a b c d - t * aux s t x a b c * a) =
    wick s x - (-t*d + t^2 * residue t a b c) := by
  unfold aux gradient wick residue
  ring

variable {v : E} {A B C : E → ℝ} {D : ℝ}
  (q : Quartic μ v V A B C D) (X : StrongDual ℝ E)

omit [BorelSpace E] [IsGaussian μ] in
include q in
private theorem diff (t : ℝ) :
    Along v (fun x => aux (X v) t (X x) (A x) (B x) (C x))
      (fun x => gradient (X v) t (X x) (A x) (B x) (C x) D) := by
  intro x u
  have a := q.second x u
  have b := q.third x u
  have c := q.fourth x u
  have y := direction X v x u
  have d := ((((y.fun_pow 3).fun_sub (y.const_mul (3*X v))).fun_sub
    ((a.const_mul t).fun_mul ((y.fun_pow 2).sub_const (X v)))).fun_add
    ((((a.fun_pow 2).const_mul (t^2)).fun_sub (b.const_mul t)).fun_mul y)).fun_add
    (((c.const_mul (-t)).fun_add ((a.const_mul (3*t^2)).fun_mul b)).fun_sub
      ((a.fun_pow 3).const_mul (t^3)))
  convert d using 1 <;> try rfl
  unfold gradient
  push_cast
  ring

omit [BorelSpace E] in
include q in
theorem cost_test : Test μ v (fun x => cost (A x) (B x) (C x)) := by
  unfold cost
  repeat' first | exact q.a | exact q.b | exact q.c | apply Test.const | apply Test.add | apply Test.pow | apply Test.mul

omit [BorelSpace E] in
include q in
theorem residue_test (t : ℝ) : Test μ v (fun x => residue t (A x) (B x) (C x)) := by
  unfold residue
  repeat' first | exact q.a | exact q.b | exact q.c | apply Test.const | apply Test.sub | apply Test.add | apply Test.pow | apply Test.mul

include q in
theorem wick_mean [CompleteSpace E] [SecondCountableTopology E] (h : Centered μ)
    (hv : ∀ Y : StrongDual ℝ E, Y v = cov[X,Y; μ]) (ht : 0 ≤ t) :
    mean μ V (fun x => wick (X v) (X x)) t =
      -t*D + t^2 * mean μ V (fun x => residue t (A x) (B x) (C x)) t := by
  have u := Test.linear μ v X
  let f := fun x => aux (X v) t (X x) (A x) (B x) (C x)
  let g := fun x => gradient (X v) t (X x) (A x) (B x) (C x) D
  have tf : Test μ v f := by
    unfold f aux
    repeat' first | exact u | exact q.a | exact q.b | exact q.c | apply Test.const | apply Test.sub | apply Test.add | apply Test.pow | apply Test.mul
  have tg : Test μ v g := by
    unfold g gradient
    repeat' first | exact u | exact q.a | exact q.b | exact q.c | apply Test.const | apply Test.sub | apply Test.add | apply Test.pow | apply Test.mul
  have hw : Test μ v (fun x => wick (X v) (X x)) := by
    unfold wick
    repeat' first | exact u | apply Test.const | apply Test.sub | apply Test.add | apply Test.pow | apply Test.mul
  have o := (residue_test q t).obs
  have r := parts h X hv q.stable q.first q.a (diff q X t) tf tg ht
  have z := sub_eq_zero.mpr r
  rw [← sub q.stable ht (u.mul tf).obs
    (tg.sub (((Test.const μ v t).mul tf).mul q.a)).obs] at z
  simp only [f,g,combine] at z
  have p := (Observable.const μ (t^2)).mul o
  rw [sub q.stable ht hw.obs ((Observable.const μ (-t*D)).add p),
    add q.stable ht (Observable.const μ _) p,const q.stable ht,scale] at z
  exact sub_eq_zero.mp z

include q in
/-- A finite-coupling upper bound, using the fourth moment of the
first derivative and second moments of the next two derivatives. -/
theorem bound [CompleteSpace E] [SecondCountableTopology E] (h : Centered μ)
    (hv : ∀ Y : StrongDual ℝ E, Y v = cov[X,Y; μ]) (ht : 0 ≤ t) (hl : t ≤ 1) :
    mean μ V (fun x => X x ^ 4) t - 3 * (mean μ V (fun x => X x ^ 2) t)^2 ≤
      -t*D + t^2 * mean μ V (fun x => cost (A x) (B x) (C x)) t := by
  have a := wick_mean q X h hv ht
  have z := q.stable
  have u := QuarticGibbs.dual μ X
  have o := (Observable.const μ (6 * X v)).mul (u.pow 2)
  unfold wick at a
  rw [add z ht ((u.pow 4).sub o) (Observable.const μ _),sub z ht (u.pow 4) o,
    scale,const z ht] at a
  have le := mono z ht (residue_test q t).obs (cost_test q).obs
    (fun x => estimate ht hl (A x) (B x) (C x))
  linarith only [a,mul_le_mul_of_nonneg_left le (sq_nonneg t),
    sq_nonneg (mean μ V (fun x => X x^2) t - X v)]

end
end FromAxioms.HermiteResponse
