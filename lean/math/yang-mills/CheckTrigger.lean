import CheckFailure
import math.WilsonPlaneProduct

/-!
# Continuous detectors of a Wilson flag

The test is exactly one below threshold. Once the threshold drops
below some group chord, a nonempty open set gives a strict penalty
of positive Haar average.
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

theorem nonzero_chord (s : G.Simple) : ∃ u, 0 < G.chord u := by
  by_contra! z
  have h (u) : G.price u = 0 := by
    have e := G.chord_price u
    rw [le_antisymm (z u) (G.chord_nonneg u)] at e
    linarith
  have q : price G = 0 := ContinuousMap.ext h
  have y := price_var_pos s
  simp [q,linkVariance] at y

theorem threshold_limit (D : History G) (s : G.Simple) :
    Tendsto D.levels.clock.threshold atTop (𝓝 0) := by
  let β := D.levels.clock.hatBeta
  have t : Tendsto β atTop atTop := by
    apply tendsto_atTop_mono (f := fun m => G.slopeConstant * D.S.scale m)
    · exact fun m => le_add_of_nonneg_left D.levels.clock.bar_pos.le
    exact Tendsto.const_mul_atTop (Gauge.slopeConstant_pos s) D.S.divergent
  have u := tendsto_log_atTop.comp t
  have y := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_log_atTop.comp u)
  have v := tendsto_exp_neg_atTop_nhds_zero.comp (u.atTop_div_const (by norm_num : (0:ℝ)<4))
  apply squeeze_zero' _ _ v
  · exact Eventually.of_forall fun m => (D.levels.budget m).threshold_pos.le
  filter_upwards [y.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with m h
  have g : 1 < β m := D.levels.fits.delayed m
  have f := log_pos g
  change (log (log (β m)))^2 * exp (-log (log (β m))) < 1/4 at h
  rw [exp_neg,exp_log f,← div_eq_mul_inv,div_lt_iff₀ f] at h
  change (√(β m))⁻¹ * exp ((log (log (β m)))^2) ≤ exp (-(log (β m)/4))
  have o := lt_trans zero_lt_one g
  have e : (√(β m))⁻¹ = exp (-(log (β m)/2)) := by
    rw [← log_sqrt o.le,exp_neg,exp_log (sqrt_pos.mpr o)]
  rw [e,← exp_add,exp_le_exp]
  linarith

def trigger (G : Gauge) (t a : ℝ) : C(G.El,ℝ) :=
  ⟨fun u => exp (-a * (max 0 (G.chord u - t) / 2)),by fun_prop⟩

theorem trigger_range (t : ℝ) (p : 0 ≤ t) (h : 0 ≤ a) (u : G.El) :
    exp (-a) ≤ trigger G t a u ∧ trigger G t a u ≤ 1 := by
  change exp (-a) ≤ exp _ ∧ exp _ ≤ 1
  have y := G.chord_le_two u
  have z : max 0 (G.chord u-t) / 2 ≤ 1 := by
    have : max 0 (G.chord u-t) ≤ 2 := max_le (by norm_num) (by linarith)
    linarith
  constructor
  · apply exp_le_exp.mpr
    nlinarith
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by positivity))

def detects (G : Gauge) (t a : ℝ) := ∫ u, 1-trigger G t a u ∂G.probHaar

theorem detects_le (G : Gauge) (t a : ℝ) : detects G t a ≤ 1 := by
  have e : Continuous (fun u => 1-trigger G t a u) := by fun_prop
  have z : ∀ u, 1-trigger G t a u ≤ (1:ℝ) :=
    fun u => sub_le_self _ (exp_pos _).le
  exact (integral_mono (μ:=G.probHaar)
    (e.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const 1) z).trans_eq (by simp)

theorem detects_pos {t : ℝ} (x : 0 ≤ t) (a' : 0 < a) {u : G.El}
    (r : t < G.chord u) : 0 < detects G t a := by
  have e : Continuous (fun u => 1-trigger G t a u) := by fun_prop
  apply integral_pos_of_integrable_nonneg_ne_zero (x := u) e
    (e.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => sub_nonneg.mpr (trigger_range _ x a'.le y).2)
  apply ne_of_gt
  apply sub_pos.mpr
  apply exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr a')
    (half_pos (lt_max_of_lt_right (sub_pos.mpr r)))

theorem eventually_detects (D : History G) (s : G.Simple) :
    ∀ᶠ m in atTop, ∀ a : ℝ, 0 < a → 0 < detects G (D.levels.budget m).threshold a := by
  obtain ⟨u,y⟩ := nonzero_chord s
  filter_upwards [(threshold_limit D s).eventually (gt_mem_nhds y)] with m e
  exact fun _ h => detects_pos (D.levels.budget m).threshold_pos.le h e

def flagPlane : WilsonLocal.Plane := ⟨(0,1),by decide⟩

def detector (G : Gauge) (c : Side) (t a : ℝ) :=
  planeFactor (YM.Lattice.step (S := Per c)) flagPlane (trigger G t a)

theorem trigger_face (t a : ℝ) (x : Site c) (U : Config G c) :
    detector G c t a x U = trigger G t a (faceValue U (x,flagPlane)) := by
  apply congrArg (trigger G t a)
  simp only [faceValue,square,travel,Step.pos_read,Step.neg_read,Step.vec_neg,
    Step.vec_pos,mul_one,WilsonLocal.grid,WilsonLocal.Sides.face]
  congr 4 <;> abel_nf

theorem detector_one {t : ℝ} {x : Site c} (h : x ∉ flags t U) (a : ℝ) :
    detector G c t a x U = 1 := by
  have e : G.chord (faceValue U (x,flagPlane)) ≤ t := le_of_not_gt fun v =>
    h ((flags_spec t U x).mpr ⟨(x,flagPlane),by simp [touched,square,visits],v⟩)
  rw [trigger_face]
  simp [trigger,max_eq_left (sub_nonpos.mpr e)]

theorem detector_product (t : ℝ) (p : 0 ≤ t) (h : 0 ≤ a) (U : Config G c) :
    exp (-a * (flags t U).card) ≤ ∏ x, detector G c t a x U := by
  rw [mul_comm,exp_natCast_mul,← Finset.prod_const]
  rw [← Finset.prod_subset (Finset.subset_univ (flags t U))
    (fun x _ y => detector_one y a)]
  exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun x _ =>
    (trigger_range t p h ((squareLinks c).face (x,flagPlane) U)).1

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.threshold_limit
#print axioms WilsonPublicCheck.Blocking.eventually_detects
#print axioms WilsonPublicCheck.Blocking.trigger_face
#print axioms WilsonPublicCheck.Blocking.detector_product
