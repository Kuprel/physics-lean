import math.ExpandingComparison

/-!
# Two integrations for proper time differences

All coefficients are determined along the two compared histories.
Bounds hold on the whole time interval. Neither history has to be
close to the other for the identities or the constants to apply.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Real OrderedVolume

variable {P Q : Parameters} (A : History P) (B : History Q) {t : ℝ}

def exponent (t : ℝ) := ∫ s in (0:ℝ)..t, drift A B s
def weight (t : ℝ) := exp (exponent A B t)
def firstWeight (t : ℝ) := factor A B t / weight A B t

theorem dweight (t : ℝ) : HasDerivAt (weight A B) (weight A B t * drift A B t) t :=
  (fundamental (drift_cont A B) 0 t).exp

theorem weight_pos (s : ℝ) : 0 < weight A B s := exp_pos _

theorem weight_cont : Continuous (weight A B) :=
  continuous_iff_continuousAt.mpr fun t => (dweight A B t).continuousAt

theorem first_cont : Continuous (firstWeight A B) :=
  (factor_cont A B).div (weight_cont A B) (fun t => (weight_pos A B t).ne')

theorem exponent_bound (h : t ∈ spanTime) : |exponent A B t| ≤ 1/2 := by
  have e (s : ℝ) : HasDerivAt (exponent A B) (drift A B s) s :=
    fundamental (drift_cont A B) 0 s
  obtain ⟨s,_,k⟩ := difference h.1 (fun x _ => e x)
  have z : exponent A B 0 = 0 := by simp [exponent]
  rw [z,sub_zero,sub_zero] at k
  rw [k,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_mul (drift_bound A B s) h.2 h.1 (by norm_num)).trans (by norm_num)

theorem weight_range (h : t ∈ spanTime) : weight A B t ∈ Icc (1/2:ℝ) 2 := by
  have j : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num)
  have k := abs_le.mp (exponent_bound A B h)
  constructor
  · have r : exp (-(exponent A B t)) ≤ 2 := (exp_le_exp.mpr (by linarith)).trans j
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)] at r
    unfold weight
    linarith
  exact (exp_le_exp.mpr k.2).trans j

theorem first_range (h : t ∈ spanTime) : firstWeight A B t ∈ Icc (1/24:ℝ) 1 := by
  obtain ⟨x,y⟩ := factor_range A B t
  obtain ⟨u,v⟩ := weight_range A B h
  rw [firstWeight]
  exact ⟨(le_div_iff₀ (weight_pos A B t)).mpr (by linarith),
    (div_le_one (weight_pos A B t)).mpr (by linarith)⟩

def firstRow := integrate (firstWeight A B) (tests A)
def secondRow := integrate (weight A B) (firstRow A B)

theorem first_primitive : Primitive (tests A) (firstRow A B) (firstWeight A B) :=
  integrate_primitive (first_cont A B) (tests_cont A)

theorem row_cont : Continuous (firstRow A B) :=
  integrate_cont (first_cont A B) (tests_cont A)

theorem second_primitive : Primitive (firstRow A B) (secondRow A B) (weight A B) :=
  integrate_primitive (weight_cont A B) (row_cont A B)

theorem first_bound (h : t ∈ spanTime) : Bounded 4 (firstRow A B t) := by
  have m (x : ℝ) (hx : x ∈ spanTime) : |firstWeight A B x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(first_range A B hx).1],(first_range A B hx).2⟩
  have e := integrate_bound (first_cont A B) (tests_cont A)
    (by norm_num) (by norm_num) m (fun s _ => tests_bound A s) h
  norm_num at e
  exact e

theorem second_bound (h : t ∈ spanTime) : Bounded 2 (secondRow A B t) := by
  have m (x : ℝ) (hx : x ∈ spanTime) : |weight A B x| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(weight_range A B hx).1],(weight_range A B hx).2⟩
  have e := integrate_bound (weight_cont A B) (row_cont A B)
    (by norm_num) (by norm_num) m (fun _ hs => first_bound A B hs) h
  norm_num at e
  exact e

theorem scale_gap (h : t ∈ spanTime) :
    (A.a t-B.a t) / weight A B t = dot (firstRow A B t) (params P Q) := by
  refine same (f := fun s => (A.a s-B.a s)/weight A B s)
    (g := fun s => dot (firstRow A B s) (params P Q)) h.1 ?_ ?_
  · rw [A.start.1,B.start.1,(first_primitive A B).zero]
    simp [dot]
  intro s hs
  have m : s ∈ spanTime := ⟨hs.1,hs.2.trans h.2⟩
  have p := weight_pos A B s
  refine ⟨_,?_,(first_primitive A B).rate s (params P Q)⟩
  apply (((da A m).fun_sub (da B m)).fun_div (dweight A B s) p.ne').congr_deriv
  rw [split,extended_eq A m,extended_eq B m,firstWeight]
  field_simp
  ring

theorem time_gap (h : t ∈ spanTime) :
    A.τ t-B.τ t = dot (secondRow A B t) (params P Q) := by
  refine same (f := fun s => A.τ s-B.τ s)
    (g := fun s => dot (secondRow A B s) (params P Q)) h.1 ?_ ?_
  · rw [A.start.2,B.start.2,(second_primitive A B).zero]
    simp [dot]
  intro s hs
  have m : s ∈ spanTime := ⟨hs.1,hs.2.trans h.2⟩
  refine ⟨_,?_,(second_primitive A B).rate s (params P Q)⟩
  rw [← scale_gap A B m,mul_div_cancel₀ _ (weight_pos A B s).ne']
  exact (A.evolves s m).2.2.fun_sub (B.evolves s m).2.2

def margin : ℝ :=
  ((1/2)*(1/32/2))^3 * (((1/24)*(1/64/2))^3 * ((1/128)^3/32))

theorem margin_pos : 0 < margin := by unfold margin; positivity

theorem volume : Lower (secondRow A B) (1/4) (1/32) margin := by
  have z : Lower (tests A) (1/4) 0 0 := by
    simpa using (tests_lower A (d := 0) le_rfl)
  have w (x : ℝ) (hx : x ∈ spanTime) : 1/24 ≤ firstWeight A B x := (first_range A B hx).1
  have k := (first_primitive A B).nonnegative (fun x hx => (by linarith [w x hx])) z
  have m : Lower (tests A) (1/4) (1/64/2) ((1/128)^3/32) := by
    rw [show (1:ℝ)/64/2 = 1/128 by norm_num]
    exact tests_lower A (by norm_num)
  have e := (first_primitive A B).lift (by norm_num) w z
    (show (0:ℝ) ≤ 1/64 by norm_num) (by norm_num) m
  unfold margin
  apply (second_primitive A B).lift (by norm_num) (fun x hx => (weight_range A B hx).1)
    k (by norm_num) (by norm_num)
  rw [show (1:ℝ)/32/2 = 1/64 by norm_num]
  exact e

end
end Theory.ExpandingHistory
