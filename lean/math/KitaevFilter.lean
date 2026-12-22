import math.KitaevPropagation

/-!
# Spectral averaging and the generator of transport

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Sinc`, `Filter`, `Spectral`, `Generator`, `Moment`, `Centered`, `Excess`, `FilterMap`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band

/-! ### The compact frequency support of a power of sinc -/

open Real

theorem sinc_mul (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x=0
  · simp [h]
  rw [sinc_of_ne_zero h];field

theorem sinc_base (x : ℝ) : sinc x ^ 2 ≤ 2 * (1+x^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_one,mul_comm _ (x^2),
    ← mul_pow, sinc_mul]
  have h := abs_sinc_le_one x
  have u := abs_sin_le_one x
  nlinarith [sq_abs (sinc x),sq_abs (sin x),abs_nonneg (sinc x),abs_nonneg (sin x)]

theorem sinc_int (n : ℕ) (hn : 2 ≤ n) :
    Integrable (fun t : ℝ => sinc t ^ n) volume := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) (ae_of_all _ ?_)
  intro t
  rw [Real.norm_eq_abs, abs_pow]
  apply (pow_le_pow_of_le_one (abs_nonneg _) (abs_sinc_le_one _) hn).trans
  rw [sq_abs]
  exact sinc_base _

theorem sinc_cos_int (n : ℕ) (hn : 2 ≤ n) (w : ℝ) :
    Integrable (fun t : ℝ => cos (w*t) * sinc t ^ n) volume := by
  apply (sinc_int n hn).bdd_mul (c := 1) (by fun_prop)
  exact ae_of_all _ fun _ => abs_cos_le_one _

def dil (a t : ℝ) := a^2 * sinc (a*t)^2

theorem int_dil (a : ℝ) : Integrable (dil a) volume := by
  by_cases h : a = 0
  · unfold dil; simp [h]
  exact ((integrable_comp_mul_left_iff (fun t => sinc t^2) h).2 (sinc_int 2 le_rfl)).const_mul _

theorem eq_dil (a : ℝ) :
    (∫ t, dil a t) = |a| * ∫ t : ℝ, sinc t ^ 2 := by
  unfold dil
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => sinc t ^ 2) a,
    smul_eq_mul]
  by_cases h : a = 0
  · simp [h]
  rw [abs_inv,← sq_abs a]
  field_simp

theorem dil_sin (a t : ℝ) : dil a t * t^2 = sin (a*t)^2 := by
  rw [← sinc_mul (a*t),dil];ring

theorem cos_base (a t : ℝ) :
    cos ((2*a)*t) * sinc t^2 =
      (dil (a+1) t + dil (a-1) t - 2*dil a t)/2 := by
  by_cases h : t=0
  · simp [h,dil];ring
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [div_mul_eq_mul_div,sub_mul,add_mul,dil_sin,dil_sin,mul_assoc (2:ℝ) (dil a t),dil_sin,
    mul_assoc,mul_comm (sinc t ^ 2), ← mul_pow,sinc_mul]
  simp only [sin_sq_eq_half_sub]
  rw [show 2*((a+1)*t)=2*a*t+2*t by ring,show 2*((a-1)*t)=2*a*t-2*t by ring,
    cos_add,cos_sub,mul_assoc (2:ℝ) a]
  ring

theorem band_two (w : ℝ) (h : 2 ≤ |w|) :
    (∫ t : ℝ, cos (w*t) * sinc t ^ 2) = 0 := by
  let a := w/2
  have b : |a+1| + |a-1| = 2*|a| := by
    have u : 1 ≤ |a| := by norm_num [a,abs_div];linarith
    rcases le_total 0 a with t|t
    · rw [abs_of_nonneg t] at u
      rw [abs_of_nonneg t,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)];ring
    · rw [abs_of_nonpos t] at u
      rw [abs_of_nonpos t,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)];ring
  rw [show w=2*a by unfold a;ring]
  simp_rw [cos_base]
  rw [integral_div,integral_sub (f := fun t => dil (a+1) t + dil (a-1) t)
    ((int_dil _).add (int_dil _)) ((int_dil _).const_mul _),
    integral_add (int_dil _) (int_dil _),integral_const_mul,eq_dil,eq_dil,eq_dil,← add_mul,b]
  ring

theorem average (w t : ℝ) :
    (∫ u in Ioc (-1:ℝ) 1, cos ((w+u)*t)) = 2*cos (w*t)*sinc t := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases h : t=0
  · simp [h];norm_num
  rw [intervalIntegral.integral_comp_add_left (fun u => cos (u*t)) w,
    intervalIntegral.integral_comp_mul_right cos h,integral_cos,smul_eq_mul,
    add_mul,add_mul,one_mul,neg_one_mul,← sub_eq_add_neg,sin_add,sin_sub,sinc_of_ne_zero h]
  field_simp
  ring

theorem band (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (h : (n:ℝ) ≤ |w|) :
    (∫ t : ℝ, cos (w*t) * sinc t ^ n) = 0 := by
  induction n, hn using Nat.le_induction generalizing w with
  | base => exact band_two w (by exact_mod_cast h)
  | succ n hn ih =>
    let μ := volume.restrict (Ioc (-1:ℝ) 1)
    let f (t u : ℝ) := cos ((w+u)*t) * sinc t ^ n
    have hz : Integrable (fun _ : ℝ => (1:ℝ)) μ := by
      exact integrableOn_const (measure_Ioc_lt_top ..).ne
    have hf : Integrable (Function.uncurry f) (volume.prod μ) := by
      apply ((sinc_int n hn).mul_prod hz).bdd_mul (f := fun p : ℝ × ℝ => cos ((w+p.2)*p.1))
        (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _) |>.congr
      exact ae_of_all _ fun p => by simp [f,Function.uncurry]
    have e (t : ℝ) : ∫ u, f t u ∂μ = 2*(cos (w*t)*sinc t^(n+1)) := by
      dsimp only [μ,f]
      rw [integral_mul_const, average,pow_succ];ring
    have v : (∫ u, ∫ t, f t u ∂volume ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
      apply ih
      push_cast at h
      have k : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
      have s := abs_sub (w+u) u
      rw [add_sub_cancel_right] at s
      linarith
    rw [← integral_integral_swap hf] at v
    simp_rw [e] at v
    rw [integral_const_mul] at v
    linarith

theorem band_complex (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (h : (n:ℝ) ≤ |w|) :
    (∫ t : ℝ, sinc t ^ n • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  have v : (∫ t : ℝ, sin (w*t)*sinc t^n) = 0 := by
    have z := integral_neg_eq_self (fun t : ℝ => sin (w*t) * sinc t^n) volume
    simp only [mul_neg, sin_neg,sinc_neg,neg_mul,integral_neg] at z
    linarith
  have u : Integrable (fun t : ℝ => sin (w*t) * sinc t^n) volume :=
    (sinc_int n hn).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_sin_le_one _)
  have e (t : ℝ) : sinc t ^ n • Complex.exp (↑(w*t)*Complex.I) =
      ↑(cos (w*t)*sinc t^n) + ↑(sin (w*t)*sinc t^n)*Complex.I := by
    simp only [Complex.real_smul,Complex.exp_mul_I,Complex.ofReal_mul,
      Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  simp_rw [e]
  rw [integral_add (f := fun t => (↑(cos (w*t)*sinc t^n):ℂ))
    (g := fun t => ↑(sin (w*t)*sinc t^n)*Complex.I)
    ((sinc_cos_int n hn w).ofReal (𝕜 := ℂ)) (u.ofReal.mul_const Complex.I),integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal,band n hn w h,v]
  simp

end Band

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Spectral averaging in finite volume -/

section Linear
variable {A : Type*} [CStarAlgebra A]

def bracketL (u : A) : A →L[ℝ] A where
  toFun x := br u x
  map_add' := br_add u
  map_smul' c x := br_smul u x c
  cont := by unfold br;fun_prop

def involL : A →L[ℝ] A where
  toFun := star
  map_add' := star_add
  map_smul' _ _ := by simp
  cont := continuous_star

def autoL (φ : A ≃⋆ₐ[ℂ] A) : A →L[ℝ] A where
  toFun := φ
  map_add' := map_add φ
  map_smul' c x := by rw [← Complex.coe_smul,map_smul,Complex.coe_smul];rfl
  cont := (StarAlgEquiv.isometry φ).continuous

def Shift.sumL {N : ℕ} (T : Shift N A) : A →L[ℝ] A where
  toFun := T.S
  map_add' := T.S_add
  map_smul' := T.S_real
  cont := by
    unfold Shift.S
    exact continuous_finsetSum _ fun i _ => (StarAlgEquiv.isometry _).continuous

theorem br_int {y : ℝ → A} (g : A) (h : Integrable y volume) :
    br g (∫ t, y t) = ∫ t, br g (y t) := ((bracketL g).integral_comp_comm h).symm

theorem br_interval {y : ℝ → A} (g : A) {a b : ℝ} (h : IntervalIntegrable y volume a b) :
    br g (∫ t in a..b, y t) = ∫ t in a..b, br g (y t) :=
  ((bracketL g).intervalIntegral_comp_comm h).symm

end Linear

section Spectral
variable {A : Type*} [CStarAlgebra A] {H K x : A}

theorem evol_int (H x : A) (a b : ℝ) :
    IntervalIntegrable (fun t => evolve H t x) volume a b :=
  (evolve_cont continuous_const continuous_id x).intervalIntegrable _ _

end Spectral

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Volume-independent bounds on the generator of transport -/

set_option exponentiation.threshold 2048
namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {i : ℤ} {g : Register N}

instance inside_closed (N : ℕ) [NeZero N] (m : ℕ) :
    IsClosed (insideSpace N m : Set (Register N)) :=
  (insideSpace N m).closed_of_finiteDimensional

theorem tail_int (m : ℕ) {y : ℝ → Register N} (h : Integrable y volume)
    {g : ℝ → ℝ} (a : Integrable g volume) (k : ∀ t, tail m (y t) ≤ g t) :
    tail m (∫ t, y t) ≤ ∫ t, g t := by
  rw [tail, ← (insideSpace N m).mkQL.integral_comp_comm h]
  exact norm_integral_le_of_norm_le a (ae_of_all _ k)

theorem tail_interval (m : ℕ) {y : ℝ → Register N} {a b C : ℝ}
    (h : IntervalIntegrable y volume a b) (k : ∀ t ∈ Ι a b, tail m (y t) ≤ C) :
    tail m (∫ t in a..b, y t) ≤ C*|b-a| := by
  rw [tail, ← (insideSpace N m).mkQL.intervalIntegral_comp_comm h]
  exact intervalIntegral.norm_integral_le_of_norm_le_const k

theorem tail_smul {x : Register N} {b : ℝ} (h : 0 ≤ b) (m : ℕ) :
    tail m (b • x) = b * tail m x := by
  rw [tail, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h, tail]

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band
open Real

theorem sinc_poly {t : ℝ} (h : t ∈ Ioc 0 1) :
    |t| * sinc t^20 ≤ t*(1-3/20*t^2)^20 := by
  have p := h.1
  have q := h.2
  have r := sin_bound (show |t| ≤ 1 by rw [abs_of_pos p];exact q)
  rw [abs_of_pos p] at r ⊢
  apply mul_le_mul_of_nonneg_left _ p.le
  have l : 0 ≤ sinc t := by
    rw [sinc_of_ne_zero p.ne']
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi p.le (by linarith [pi_gt_three])) p.le
  apply pow_le_pow_left₀ l
  rw [sinc_of_ne_zero p.ne',div_le_iff₀ p]
  have b : t^5 ≤ t^3 := pow_le_pow_of_le_one p.le q (by decide)
  linarith [(abs_le.mp r).2,show 0 ≤ t^3 by positivity]

theorem sinc_local_integral :
    (∫ t in Ioc (0:ℝ) 1, |t| * sinc t^20) ≤ 10/63 := by
  let G (t : ℝ) := -(10/63)*(1-3/20*t^2)^21
  let g (t : ℝ) := t*(1-3/20*t^2)^20
  have k : Continuous g := by unfold g; fun_prop
  have v : Continuous (fun t : ℝ => |t| * sinc t^20) := by fun_prop
  have a (x : ℝ) : HasDerivAt G (g x) x := by
    unfold G g
    have z := (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).const_mul (3/20:ℝ))
    convert (z.pow 21).const_mul (-(10/63):ℝ) using 1 <;> first | rfl | norm_num; ring
  apply (setIntegral_mono_on (v.integrableOn_Ioc ..) (k.integrableOn_Ioc ..)
    measurableSet_Ioc (fun _ h => sinc_poly h)).trans
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => a x) (k.intervalIntegrable _ _)]
  norm_num [G]

end Band

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

/-- The centered perturbation is half a reflection. -/
def residual (N : ℕ) [NeZero N] := V N - (2:ℝ) • h N 0

theorem residual_norm (hN : 2 < N) : ‖residual N‖ ≤ 1/2 := by
  let a := 1-(p N).e 0
  let b := 1-(q N).e 1
  have pa : IsStarProjection a := ((p N).proj _).one_sub
  have pb : IsStarProjection b := ((q N).proj _).one_sub
  have ab : Commute a b := cmp hN
  have v : Commute a (1-b) := (Commute.one_right _).sub_right ab
  have w : Commute (1-a) b := (Commute.one_left _).sub_left ab
  have q : Commute (1-b) (1-a) := (Commute.one_right _).sub_right v.symm
  have r : a*(1-b)*((1-a)*b) = 0 := by
    rw [← mul_assoc, mul_assoc a (1-b),q.eq,
      ← mul_assoc a, mul_sub a, mul_one,pm pa,sub_self,zero_mul,zero_mul]
  have t := (pa.mul pb.one_sub v).add
    (pa.one_sub.mul pb w) r
  have z : residual N = a*(1-b)+(1-a)*b-(1/2:ℝ) • (1:Register N) := by
    rw [mul_sub a 1 b,sub_mul 1 a b,mul_one,one_mul,residual,h_0,V,two_smul]
    unfold a b
    abel
  rw [z]
  exact centered t

theorem residual_off : Off 0 2 (residual N) := fun i g hg h =>
  (offV i g hg h).sub_right ((offh _ i g hg h).smul_right _)

theorem residual_even : EvenOp (residual N) :=
  (show Commute _ _ from PiV).sub_right ((show Commute _ _ from Ph _).smul_right _)

theorem residual_sa (hN : 2 < N) : IsSelfAdjoint (residual N) :=
  Vself.sub ((IsSelfAdjoint.all _).smul (hself hN 0))

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band
open Real

/-! ### How much time lies beyond a prescribed propagation distance -/

theorem no_drop {F D : ℝ → ℝ} (df : ∀ x, HasDerivAt F (D x) x) (f0 : F 0 = 0)
    (dn : ∀ x, 0 ≤ x → 0 ≤ D x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x := by
  have e : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=D) (convex_Ici _)
      (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).hasDerivWithinAt)
    intro t ht
    exact dn t (interior_subset ht)
  rw [← f0]
  exact e (by simp) hx hx

theorem cos_upper_four (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => 1-t^2/2+t^4/24-cos t)
    (D:=fun t => sin t-(t-t^3/6)) _ (by norm_num)
    (fun _ h => sub_nonneg.mpr (sin_ge_sub_cube h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert (((hasDerivAt_const t (1:ℝ)).sub ((a.pow 2).div_const (2:ℝ))).add
    ((a.pow 4).div_const (24:ℝ))).sub (hasDerivAt_cos _) using 1 <;> first | rfl | norm_num;ring

theorem sin_upper_five (x : ℝ) (hx : 0 ≤ x) :
    sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => t-t^3/6+t^5/120-sin t)
    (D:=fun t => 1-t^2/2+t^4/24-cos t) _ (by norm_num)
    (fun t h => sub_nonneg.mpr (cos_upper_four t h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert ((a.sub ((a.pow 3).div_const (6:ℝ))).add
    ((a.pow 5).div_const (120:ℝ))).sub (hasDerivAt_sin _) using 1 <;> first | rfl | norm_num;ring

def major (t : ℝ) := 1-29/200*t^2

theorem sinc_major {t : ℝ} (p : 0 < t) (q : t ≤ 3/2) :
    0 ≤ sinc t ∧ sinc t ≤ major t := by
  rw [sinc_of_ne_zero p.ne']
  refine ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi p.le (by linarith [pi_gt_three])) p.le,?_⟩
  rw [div_le_iff₀ p,major]
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le q 2) (pow_nonneg p.le 3)
  linarith [sin_upper_five t p.le,show 0 ≤ t^3 by positivity]

def remain (a t : ℝ) := max 0 (|t| - a)
def raw (a t : ℝ) := remain a t * sinc t^20

theorem remain_nn (a t : ℝ) : 0 ≤ remain a t := le_max_left ..
theorem remain_le {a : ℝ} (h : 0 ≤ a) (t : ℝ) : remain a t ≤ |t| :=
  max_le (abs_nonneg _) (sub_le_self _ h)
theorem raw_cont (a : ℝ) : Continuous (raw a) := by unfold raw remain; fun_prop

-- A cubic in t which touches t-a at the chosen positive b.
def cubic (a b t : ℝ) := (1-3*a/(2*b))*t + a/(2*b^3)*t^3

theorem cubic_over {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t) :
    t-a ≤ cubic a b t := by
  have k : 0 ≤ a*(t-b)^2*(t+2*b) := by positivity
  rw [← sub_nonneg,cubic]
  field_simp
  linarith

def primitive (a b t : ℝ) :=
  -((1-3*a/(2*b))*100/609*major t^21 +
    a/(2*b^3)*(200/29)*(100/609*major t^21-50/319*major t^22))

theorem derivative_primitive (a b t : ℝ) :
    HasDerivAt (primitive a b) (cubic a b t * major t^20) t := by
  have v : HasDerivAt major (-(29/100)*t) t := by
    unfold major
    convert (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).pow 2).const_mul (29/200:ℝ))
      using 1 <;> first | rfl | norm_num;ring
  let u := (v.pow 21).const_mul ((1-3*a/(2*b))*100/609)
  let y := (v.pow 21).const_mul (100/609:ℝ)
  let z := (v.pow 22).const_mul (50/319:ℝ)
  have g := (u.add ((y.sub z).const_mul (a/(2*b^3)*(200/29)))).neg
  convert g using 1 <;> try rfl
  unfold cubic
  norm_num
  rw [show major t ^ 21 = major t ^ 20 * (1-29/200*t^2) by rw [pow_succ];rfl]
  ring

end Band

end
end Theory.KitaevStrict
