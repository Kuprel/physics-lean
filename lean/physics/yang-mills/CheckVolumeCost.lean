import CheckCrowding

/-!
# The volume cost of discarding the signed exterior sums

Bounding the anchored maximum by its absolute flag-count bound
produces a partition ratio growing at least exponentially in volume.
This failure is for the upper estimate. It leaves open a uniform
bound on the ratio with the actual signed sums retained.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

open Real WilsonResampling
attribute [local instance] prior_left prior_right
variable {a : ℝ} {R : Rep G c} {D : History G}

variable {m N p : ℕ}

variable {δ w : ℝ}
open WilsonPacking

def surcharge (R : Rep G c) (a : ℝ) (U : Config G c) :=
  exp (-a * (flags R.p.threshold U).card)

theorem surcharge_env (R : Rep G c) (y : 0 < a) : Envelope (surcharge R a) := by
  refine ⟨?_,1,?_⟩
  · intro S _
    exact flag_event _ (fun J => exp (-a*J.card) ∈ S)
  intro U
  rw [surcharge,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr y.le) (Nat.cast_nonneg _))

theorem gas_charge (h : R.activities.KBound R.p w) (t : w ≤ 1) (z : 0 < δ)
    (b : δ ≤ R.p.supportExponent) (U : Config G c) :
    gas R U ≤ surcharge R (2*unitCost R.p δ) U := by
  have y : 0 ≤ 2*unitCost R.p δ := mul_nonneg (by norm_num) (unit_pos _ z).le
  have k : 2 * unitCost R.p δ * (((2*R.p.B+1)^4 : ℕ) : ℝ) ≤ R.p.supportExponent := by
    rw [mul_assoc,unit_eq]
    linarith
  have l := inventory_bound (fun i => (R.activities.forced i).inventory_sup)
    (fun i => (R.activities.forced i).inventory_ne)
    (charge_paid h t U) (fun i => cover_volume R.p.B (footprint R.activities i)) y k
    (flags R.p.threshold U)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs,← Complex.norm_real,gas,ordinary_id]
  exact l

theorem inverse_point (h : 0 < R.eval U) (b : gas R U ≤ surcharge R (2*a) U) (t : ℝ) :
    2 * exp t * R.eval U ≤ exp (R.exponent U) * surcharge R a U +
      exp (2*t) * (surcharge R a U * R.eval U) := by
  let x := a * ((flags R.p.threshold U).card:ℝ)
  have v : surcharge R a U = exp (-x) := by rw [surcharge,neg_mul]
  have e : surcharge R (2*a) U = exp (-(2*x)) := by
    rw [surcharge,neg_mul,mul_assoc]
  have l : 2 ≤ exp (x-t) + exp (t-x) := by
    linarith only [add_one_le_exp (x-t),add_one_le_exp (t-x)]
  have u := mul_le_mul_of_nonneg_right l (exp_pos t).le
  rw [add_mul,← exp_add,← exp_add,sub_add_cancel,show t - x + t = 2*t + -x by ring,exp_add] at u
  rw [v]
  apply (mul_le_mul_of_nonneg_right u h.le).trans
  rw [add_mul,mul_assoc (exp (2*t))]
  apply add_le_add_left
  rw [Rep.eval,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left b (exp_pos x).le).trans_eq
  rw [e,← exp_add]
  congr 1
  ring

def volumeRatio (R : Rep G c) (δ : ℝ) :=
  (∫ U, exp (R.exponent U) * surcharge R (unitCost R.p δ) U ∂YM.Wilson.prior G c) /
    (∫ U, R.eval U ∂YM.Wilson.prior G c)

theorem peak_vs_volume {σ C Λ ε : ℝ} (l : R.Lawful σ C Λ ε w) (a : w ≤ 1)
    (h : ∀ U, 0 < R.eval U) (z : 0 < δ) (b : δ ≤ R.p.supportExponent) (o : Site c) :
    peakRatio o R δ ≤ volumeRatio R δ := by
  have y : δ/2 ≤ R.p.supportExponent := by linarith
  have q := peak_envelope l.labels.boundK a l.labels.forced z y o
  have e := (R.exponentEnv l).exp
  apply div_le_div_of_nonneg_right _ (integral_nonneg fun U => (h U).le)
  exact integral_mono ((e.mul q).integrable _)
    ((e.mul (surcharge_env _ (unit_pos _ z))).integrable _)
    fun U => mul_le_mul_of_nonneg_left (peak_bound l.labels.boundK a z y o U) (exp_pos _).le

theorem volume_lower (h : D.Selected) (v : m < N) (z : 0 < δ)
    (b : δ ≤ (D.levels.budget m).supportExponent) (p : ℕ) :
    exp (frequency D m (unitCost (D.levels.budget m) δ) * sites (D.S.side m p)) ≤
      volumeRatio (D.rep N p m) δ := by
  let R := D.rep N p m
  let μ := YM.Wilson.prior G (D.S.side m p)
  have y := h.represents N p m v.le
  have e : R.p = D.levels.budget m := y.vac
  rw [← e] at b ⊢
  let a := unitCost R.p δ
  let t := frequency D m a * sites (D.S.side m p)
  have j := gas_charge y.good.labels.boundK (allowance_small D m) z b
  have f := R.envelope y.good
  have r := (R.exponentEnv y.good).exp
  have g := surcharge_env R (unit_pos R.p z)
  have l := integral_mono ((f.integrable μ).const_mul (2*exp t))
    (((r.mul g).integrable μ).add (((g.mul f).integrable μ).const_mul (exp (2*t))))
    (fun U => inverse_point (R := R) (a := a) (law_positive h N p m v U) (j U) t)
  have q := crowd_laplace h v (unit_pos R.p z) g (fun _ => le_rfl)
  have w : 0 < ∫ U, R.eval U ∂μ :=
    WilsonResampling.partition_pos μ (law h N p m v) (law_positive h N p m v)
  rw [volumeRatio,le_div_iff₀ w]
  simp only [Pi.add_apply,integral_add ((r.mul g).integrable μ) (((g.mul f).integrable μ).const_mul _),
    integral_const_mul] at l
  have u := mul_le_mul_of_nonneg_left q (exp_pos (2*t)).le
  rw [← mul_assoc (exp _) (exp _),← exp_add,neg_mul] at u
  change _ ≤ exp (2*t + -t) * (∫ U, R.eval U ∂μ) at u
  rw [show 2*t + -t = t by ring] at u
  change exp t * (∫ U, R.eval U ∂μ) ≤ ∫ U, exp (R.exponent U) * surcharge R a U ∂μ
  linarith only [l,u]

theorem volume_obstruction (h : D.Selected) (s : G.Simple) :
    ∀ᶠ m in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ (D.levels.budget m).supportExponent →
      ∃ b : ℝ, 0 < b ∧ ∀ N p, m < N →
        exp (b * sites (D.S.side m p)) ≤ volumeRatio (D.rep N p m) δ := by
  filter_upwards [eventually_detects D s] with m q
  intro δ z b
  exact ⟨_,frequency_pos (q _ (unit_pos _ z)),fun _ p v => volume_lower h v z b p⟩

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.gas_charge
#print axioms WilsonPublicCheck.Blocking.peak_vs_volume
#print axioms WilsonPublicCheck.Blocking.volume_lower
#print axioms WilsonPublicCheck.Blocking.volume_obstruction
