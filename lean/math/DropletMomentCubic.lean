import math.DropletMomentOrder

/-!
# A sharp cubic inequality for five moments of a positive measure

Integrate a polynomial nonnegative on the whole half-line. The
exponents are m plus 0, 2, 3, 4 and 6 times an arbitrary step.
No probability normalization or negative moment is required.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


def cubicTest (a b c d e u s : ℝ) :=
  u^6*a + 3*u^2*(u^2-s^2)*b + 2*s^3*c + 3*(u^2-s^2)*d + e

theorem cubic_identity (x u s : ℝ) :
    cubicTest 1 (x^2) (x^3) (x^4) (x^6) u s =
      (x^2-s*x+u^2)^2 * (x^2+2*s*x+u^2) := by
  unfold cubicTest
  ring

variable {μ : Measure ℝ} {u s : ℝ}

theorem Law.cubic (l : Law μ) (m h : ℕ) (hs : 0 ≤ s) (u : ℝ) :
    0 ≤ cubicTest (moment μ m) (moment μ (m+h*2)) (moment μ (m+h*3))
      (moment μ (m+h*4)) (moment μ (m+h*6)) u s := by
  let f := fun i : ℕ => fun x : ℝ => x^(m+h*i)
  have w : 0 ≤ ∫ x, cubicTest (x^m) (f 2 x) (f 3 x) (f 4 x) (f 6 x) u s ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [l.support] with x p
    have k : cubicTest (x^m) (f 2 x) (f 3 x) (f 4 x) (f 6 x) u s =
        x^m * cubicTest 1 ((x^h)^2) ((x^h)^3) ((x^h)^4) ((x^h)^6) u s := by
      simp only [cubicTest,f,pow_add,pow_mul]
      ring
    rw [k,cubic_identity]
    positivity
  have i (n : ℕ) : Integrable (f n) μ := l.finite _
  have a := (l.finite m).const_mul (u^6)
  have b := (i 2).const_mul (3*u^2*(u^2-s^2))
  have c := (i 3).const_mul (2*s^3)
  have d := (i 4).const_mul (3*(u^2-s^2))
  have ab : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x) μ := a.add b
  have abc : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x+2*s^3*f 3 x) μ :=
    ab.add c
  have abcd : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x+
      2*s^3*f 3 x+3*(u^2-s^2)*f 4 x) μ := abc.add d
  unfold cubicTest at w
  rw [integral_add abcd (i 6),integral_add abc d,
    integral_add ab c,integral_add a b,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul] at w
  exact w

theorem Law.center (l : Law μ) (m h : ℕ) :
    moment μ (m+h*3)^2 ≤ moment μ (m+h*2) * moment μ (m+h*4) := by
  have p := l.ordered h (show m+h*2 ≤ m+h*3 by omega)
  dsimp only at p
  rw [show m+h*2+h = m+h*3 by omega,show m+h*3+h = m+h*4 by omega,
    div_le_div_iff₀ (l.pos _) (l.pos _),← sq,mul_comm (moment μ (m+h*4))] at p
  exact p

theorem sum_bound {b d v u : ℝ} (e : v^2 = b*d) (hb : 0 < b) :
    2*u*v ≤ u^2*b+d := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [sq_nonneg (u*b-v),e]

theorem cubic_bound {a b c d e u v l : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hb : 0 < b)
    (t : u^6*a+e = 2*u^3*l) (q : v^2 = b*d) (k : c^2 ≤ b*d)
    (p : 0 ≤ cubicTest a b c d e u (2*u*v/c)) :
    v * (4*v^2 - 3*c^2) ≤ l*c^2 := by
  have w := mul_le_mul_of_nonneg_left (sum_bound (u:=u) q hb)
    (show 0 ≤ 3*u^2*(4*v^2-c^2) by
      have : 0 ≤ 4*v^2-c^2 := by linarith only [k,q,sq_nonneg v]
      positivity)
  have z := mul_nonneg (sq_nonneg c) p
  unfold cubicTest at z
  field_simp at z
  apply le_of_mul_le_mul_left _ (show 0 < 2*u^3 by positivity)
  linarith only [z,w,congrArg (· * c^2) t]


theorem cubic_square {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (k : c^2 ≤ b*d) (p : ∀ s : ℝ, 0 ≤ s → ∀ u : ℝ, 0 ≤ cubicTest a b c d e u s) :
    b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) := by
  let u : ℝ := (e/a)^((↑(6:ℕ) : ℝ)⁻¹)
  have hu : 0 < u := by unfold u; positivity
  have eq : u^6*a = e := by
    unfold u
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide),div_mul_cancel₀ _ ha.ne']
  let v := Real.sqrt (b*d)
  have q : v^2 = b*d := Real.sq_sqrt (by positivity)
  have hv : 0 < v := by unfold v; positivity
  have t : u^6*a+e = 2*u^3*(u^3*a) := by linarith only [eq]
  have y := cubic_bound hu hc hb t q k (p _ (by positivity) u)
  have w : 0 ≤ 4*v^2-3*c^2 := by linarith only [k,q,sq_nonneg v]
  have g := pow_le_pow_left₀ (mul_nonneg hv.le w) y 2
  rw [mul_pow,q,mul_pow,mul_pow,← pow_mul] at g
  rw [show a*e = u^(3*2)*a^2 by rw [← eq]; ring,mul_comm ((c^2)^2)]
  exact g

theorem Law.cubic_square (l : Law μ) (m h : ℕ) :
    let a := moment μ m
    let b := moment μ (m+h*2)
    let c := moment μ (m+h*3)
    let d := moment μ (m+h*4)
    let e := moment μ (m+h*6)
    b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) :=
  MomentFit.cubic_square (l.pos _) (l.pos _) (l.pos _) (l.pos _) (l.pos _) (l.center m h)
    fun _ z => l.cubic m h z

end
end Theory.Droplet.MomentFit
