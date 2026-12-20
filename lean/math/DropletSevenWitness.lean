import math.DropletMomentFit

/-!
# A positive polynomial with no sixth-order term

The coefficient at six vanishes, so the witness never uses a moment
of the missing charge-one state. It is nonnegative on the whole
nonnegative axis. At rank seven it will have a strictly negative value
on the normalized experimental moments.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

def coeff : Fin 8 → ℝ := ![21600,-102119,155918,-83207,16846,-974,0,1]

def test (m : ℕ → ℝ) :=
  21600*m 0 - 102119*m 1 + 155918*m 2 - 83207*m 3 + 16846*m 4 - 974*m 5 + m 7

theorem expansion (m : ℕ → ℝ) : (∑ i : Fin 8, coeff i*m i.val) = test m := by
  norm_num [Fin.sum_univ_succ,coeff,test]
  ring

theorem sos (x : ℝ) :
    test (fun j => x^j) = 24*(-30+71*x-24*x^2+x^3)^2 + x*(11+17*x-12*x^2+x^3)^2 := by
  unfold test
  ring

theorem Law.test_nonneg {μ : Measure ℝ} (h : Law μ) {b : ℝ} (hb : 0 < b) :
    0 ≤ test (fun i => b^i * moment μ i) := by
  let f := fun (i : Fin 8) (x : ℝ) => (coeff i*b^i.val)*x^i.val
  have k : 0 ≤ ∫ x, ∑ i, f i x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have e : (∑ i, f i x) = test (fun j => (b*x)^j) := by
      rw [← expansion]
      simp only [f,mul_pow,mul_assoc]
    rw [e,sos]
    positivity
  rw [integral_finsetSum _ (fun i _ => (h.finite i.val).const_mul (coeff i*b^i.val))] at k
  rw [← expansion]
  simpa only [f,integral_const_mul,mul_assoc,moment] using k

theorem negative : test (fun j => column 7 (7-j)) = -6735738896/823543 := by
  norm_num [test,column,Finset.sum_range_succ,Nat.factorial]

theorem scale_test (a : ℝ) (m : ℕ → ℝ) : test (fun i => a*m i) = a*test m := by
  unfold test
  ring

/-- Two common gains on the seven selected transitions leave only
a mass normalization and one dilation of the radial coordinate. -/
theorem calibrate {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {r : ℕ → ℝ} (h : 0 < r 4)
    (e0 : u*r 2 = r 0) (e1 : u*r 3 = r 1) (e2 : u*r 4 = r 2)
    (e3 : u*r 5 = r 3) (e5 : u*r 7 = r 5) (g0 : v*r 3 = r 0) (g1 : v*r 4 = r 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ j ≤ 7, j ≠ 6 → b^j*r j = r 0 := by
  have s : v^2 = u^3 := by
    apply mul_right_cancel₀ h.ne'
    linear_combination v*g1 - v*e1 + u*g0 - u*e0 - u^2*e2
  let b := v/u
  have sqb : b^2 = u := by
    unfold b
    rw [div_pow,s]
    field_simp
  have cub : b*u = v := div_mul_cancel₀ _ hu.ne'
  have first : b*r 1 = r 0 := by rw [← e1,← mul_assoc,cub,g0]
  have next (j : ℕ) (a : b^j*r j = r 0) (e : u*r (j+2) = r j) :
      b^(j+2)*r (j+2) = r 0 := by rw [pow_add,sqb,mul_assoc,e,a]
  have zero : b^0*r 0 = r 0 := by simp
  have two := next 0 zero e0
  have three := next 1 (by simpa using first) e1
  have five := next 3 three e3
  refine ⟨b,by unfold b; positivity,?_⟩
  intro j hj h6
  interval_cases j
  · exact zero
  · simpa using first
  · exact two
  · exact three
  · exact next 2 two e2
  · exact five
  · exact (h6 rfl).elim
  exact next 5 five e5

end
end Theory.Droplet.MomentFit
