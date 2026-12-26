import Mathlib
import math.Irreducible

/-!
# A polynomial tail forced by two radial identities and a positive kernel

A second primitive of J on a finite interval permits an estimate without
assuming integrability at infinity. The uniform lower bound W ≥ u K then
improves from u to (2 + 7u) / 9. The fixed point gives decay of order six.
-/

set_option autoImplicit false

namespace Theory.WilsonRadial
noncomputable section
open Filter Topology MeasureTheory Real Set

structure Profile where
  X : ℝ → ℝ
  W : ℝ → ℝ
  K : ℝ → ℝ
  J : ℝ → ℝ
  x_pos : ∀ r, 0 < r → 0 ≤ X r
  w_pos : ∀ r, 0 < r → 0 ≤ W r
  x_deriv : ∀ r, 0 < r → HasDerivAt X (-W r) r
  radial : ∀ r, 0 < r → r * K r = 7 * X r
  k_deriv : ∀ r, 0 < r → HasDerivAt K (-(r * J r) / 9) r

variable {f d : ℝ → ℝ}

theorem decreasing (h : ∀ r, 0 < r → HasDerivAt f (d r) r)
    (b : ∀ r, 0 < r → d r ≤ 0) : AntitoneOn f (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun r p => (h r p).continuousAt.continuousWithinAt)
    (fun r p => (h r (interior_subset p)).hasDerivWithinAt)
    (fun r p => b r (interior_subset p))

namespace Profile
variable (P : Profile) {r t z : ℝ}

def density (r : ℝ) := P.K r / r^2

def tail (z r : ℝ) := ∫ x in r..z, P.density x

def primitive (z r : ℝ) := 9*r*P.tail z r

def slope (z r : ℝ) := 9*P.tail z r - 9*P.K r/r

theorem k_pos (p : 0 < r) : 0 ≤ P.K r := by
  exact nonneg_of_mul_nonneg_right (by rw [P.radial r p]; linarith [P.x_pos r p]) p

theorem density_cts : ContinuousOn P.density (Ioi 0) := by
  exact ContinuousOn.div₀ (fun r p => (P.k_deriv r p).continuousAt.continuousWithinAt)
    (continuousOn_id.pow 2) (fun r p => pow_ne_zero _ (ne_of_gt p))

theorem tail_deriv (q : 0 < z) (p : 0 < r) : HasDerivAt (P.tail z) (-P.density r) r :=
  intervalIntegral.integral_hasDerivAt_left
    (P.density_cts.mono (ordConnected_Ioi.uIcc_subset p q)).intervalIntegrable
    (P.density_cts.stronglyMeasurableAtFilter isOpen_Ioi _ p)
    (P.density_cts.continuousAt (isOpen_Ioi.mem_nhds p))

theorem primitive_deriv (q : 0 < z) (p : 0 < r) :
    HasDerivAt (P.primitive z) (P.slope z r) r := by
  convert ((hasDerivAt_id' r).const_mul 9).mul (P.tail_deriv q p) using 1 <;> try rfl
  unfold slope density
  field_simp
  ring

theorem slope_deriv (q : 0 < z) (p : 0 < r) : HasDerivAt (P.slope z) (P.J r) r := by
  convert ((P.tail_deriv q p).const_mul 9).sub
    (((P.k_deriv r p).const_mul 9).div (hasDerivAt_id' r) p.ne') using 1 <;> try rfl
  unfold density
  field_simp
  ring

theorem primitive_pos (p : 0 < r) (b : r ≤ z) : 0 ≤ P.primitive z r :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg b fun x h =>
    div_nonneg (P.k_pos (p.trans_le h.1)) (sq_nonneg _))

@[simp] theorem primitive_self (z : ℝ) : P.primitive z z = 0 := by simp [primitive,tail]

theorem k_eq (p : 0 < r) : P.K r = 7 * P.X r / r :=
  (eq_div_iff p.ne').mpr ((mul_comm _ _).trans (P.radial r p))

theorem k_rate (p : 0 < r) : HasDerivAt P.K ((-7*P.W r - P.K r) / r) r := by
  have e : P.K =ᶠ[𝓝 r] fun x => 7 * P.X x / x :=
    (lt_mem_nhds p).mono fun x h => P.k_eq h
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  convert ((P.x_deriv r p).const_mul 7).div (hasDerivAt_id' r) p.ne' using 1 <;> try rfl
  rw [P.k_eq p]
  field_simp

theorem falling : AntitoneOn P.X (Ioi 0) :=
  decreasing (d := fun r => -P.W r) P.x_deriv fun r p => neg_nonpos.mpr (P.w_pos r p)

theorem vanishes : Tendsto P.K atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x:=7*P.X 1) |>.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t p using P.k_pos p
  filter_upwards [eventually_ge_atTop 1] with t p
  have q := zero_lt_one.trans_le p
  rw [P.k_eq q]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.falling (show (0:ℝ) < 1 by norm_num) q p) (by norm_num)) q.le

variable {u : ℝ}

theorem primitive_bound (p : 0 < t) (b : t ≤ z)
    (h : ∀ r, 0 < r → u * P.K r ≤ P.W r) :
    (2+7*u) * P.primitive z t ≤ 9 * P.K t := by
  have q := p.trans_le b
  let f (r : ℝ) := P.K r / r - (2+7*u)*P.tail z r
  let d (r : ℝ) := 7*(u*P.K r - P.W r) / r^2
  have a : AntitoneOn f (Ioi 0) := by
    refine decreasing (d:=d) ?_ fun r hr =>
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) (sub_nonpos.mpr (h r hr))) (sq_nonneg _)
    intro r hr
    convert ((P.k_rate hr).div (hasDerivAt_id' r) hr.ne').sub
      ((P.tail_deriv q hr).const_mul (2+7*u)) using 1 <;> try rfl
    unfold d density
    field_simp
    ring
  have l : 0 ≤ f z := by
    simp only [f,tail,intervalIntegral.integral_same,mul_zero,sub_zero]
    exact div_nonneg (P.k_pos q) q.le
  have v := l.trans (a p q b)
  rw [show f t = P.K t / t - (2+7*u)*P.tail z t by rfl,sub_nonneg,le_div_iff₀ p] at v
  unfold primitive
  linarith only [v]


/-- A two-dimensional Gram determinant. The second vector comes from a
time interval of length s. Its squared norm is a mixed difference. -/
def Gram : Prop :=
  ∀ t s, 0 < t → 0 < s →
    (P.K t - P.K (t+s))^2 ≤ P.W t *
      (P.primitive (t+2*s) t - 2*P.primitive (t+2*s) (t+s))

theorem improve (g : P.Gram) (l : 0 ≤ u) (h : ∀ r, 0 < r → u * P.K r ≤ P.W r)
    (p : 0 < t) : (2+7*u)/9 * P.K t ≤ P.W t := by
  have v := P.w_pos t p
  rcases (P.k_pos p).eq_or_lt with a|a
  · rwa [← a,mul_zero]
  have k : Tendsto (fun s : ℝ => P.K (t+s)) atTop (𝓝 0) :=
    P.vanishes.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have r : (P.K t - 0)^2 * (2+7*u) ≤ P.W t * (9 * P.K t) := by
    refine le_of_tendsto (((tendsto_const_nhds.sub k).pow 2).mul_const _) ?_
    filter_upwards [eventually_gt_atTop 0] with s b
    have j := P.primitive_pos (z:=t+2*s) (add_pos p b) (by linarith)
    apply (mul_le_mul_of_nonneg_right (g t s p b) (by positivity : 0 ≤ 2+7*u)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ v
    have i := P.primitive_bound (z:=t+2*s) p (by linarith) h
    nlinarith only [i,mul_nonneg j (by positivity : 0 ≤ 2+7*u)]
  apply le_of_mul_le_mul_right _ a
  linarith only [r]

theorem sharp (g : P.Gram) (p : 0 < t) : P.K t ≤ P.W t := by
  have a : (0:ℝ) ≤ 7/9 := by norm_num
  have b : (7:ℝ)/9 < 1 := by norm_num
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one a b
  have h (n : ℕ) (r : ℝ) (q : 0 < r) : (1 - (7/9)^n)*P.K r ≤ P.W r := by
    induction n generalizing r with
    | zero => simpa using P.w_pos r q
    | succ n ih =>
      rw [pow_succ,show (1:ℝ)-(7/9)^n*(7/9) = (2+7*(1-(7/9)^n))/9 by ring]
      exact P.improve g (sub_nonneg.mpr (pow_le_one₀ a b.le)) ih q
  have k := le_of_tendsto ((tendsto_const_nhds.sub l).mul_const (P.K t))
    (Eventually.of_forall fun n => h n t p)
  simpa using k


theorem weighted_derivative (g : P.Gram) :
    AntitoneOn (fun r => r^7 * P.X r) (Ioi 0) := by
  refine decreasing (d:=fun r => r^6 * (r*P.K r - r*P.W r)) ?_ ?_
  · intro r p
    convert ((hasDerivAt_id' r).pow 7).mul (P.x_deriv r p) using 1 <;> try rfl
    rw [P.radial r p]
    norm_num
    ring
  intro r p
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (P.sharp g p) p.le))

variable {A : ℝ → ℝ} {b : ℝ}

theorem tail_le (g : P.Gram) (h : ∀ t, 0 < t → HasDerivAt A (-P.X t) t)
    (l : Tendsto A atTop (𝓝 b)) (p : 0 < t) : 6*(A t - b) ≤ t * P.X t := by
  have m : AntitoneOn (fun r => r*P.X r - 6*A r) (Ioi 0) := by
    refine decreasing (d:= fun r => r*P.K r - r*P.W r) ?_ ?_
    · intro r q
      convert ((hasDerivAt_id' r).mul (P.x_deriv r q)).sub
        ((h r q).const_mul 6) using 1 <;> try rfl
      rw [P.radial r q]
      ring
    intro r q
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (P.sharp g q) q.le)
  have v : -(6*b) ≤ t*P.X t - 6*A t := by
    refine le_of_tendsto ((l.const_mul 6).neg) ?_
    filter_upwards [eventually_ge_atTop t] with r u
    have q := p.trans_le u
    apply le_trans _ (m p q u)
    linarith only [mul_nonneg q.le (P.x_pos r q)]
  linarith only [v]

/-- A sixth-power bound relative to any earlier time. -/
theorem decay (g : P.Gram) (h : ∀ t, 0 < t → HasDerivAt A (-P.X t) t)
    (l : Tendsto A atTop (𝓝 b)) :
    AntitoneOn (fun r => r^6 * (A r - b)) (Ioi 0) := by
  refine decreasing (d:=fun r => r^5 * (6*(A r - b) - r*P.X r)) ?_ ?_
  · intro r p
    convert ((hasDerivAt_id' r).pow 6).mul ((h r p).sub_const b) using 1 <;> try rfl
    norm_num
    ring
  intro r p
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (P.tail_le g h l p))


end Profile

end
end Theory.WilsonRadial
