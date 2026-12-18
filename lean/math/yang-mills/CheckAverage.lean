import CheckScreening
import math.MarkovAverage

/-!
# The conditional means for a selected Wilson history

Use the density of the actual field at every level, including the
finest Wilson measure. Each conditional mean is a continuous function
of the blocked field even though the transition kernel need only be
measurable in the fine configuration.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonResampling
namespace Blocking
open YM YM.RG YM.Lattice YM.Wilson Real
open scoped Classical

variable {G : Gauge} {c f : Side} (T : StepData c f)
attribute [local instance] prior_left prior_right

open MarkovAverage

variable {A : History G} (h : A.Selected) (N p m : ℕ)

def weight (v : m ≤ N) : C(Config G (A.S.side m p),ℝ) := by
  refine ⟨(A.rep N p m).eval,?_⟩
  rcases v.eq_or_lt with rfl|u
  · rw [(h.starts m p).2]
    exact bare_cont _
  exact law_continuous h N p m u

theorem weight_pos (v : m ≤ N) (U) : 0 < weight h N p m v U := by
  change 0 < (A.rep N p m).eval U
  rcases v.eq_or_lt with rfl|u
  · rw [(h.starts m p).2]
    exact bare_pos _ _
  exact law_positive h N p m u U

def state (v : m ≤ N) : MarkovAverage.Law (Config G (A.S.side m p)) where
  mean := mean (YM.Wilson.prior G (A.S.side m p)) (weight h N p m v)
  one := mean_one _ _ (weight_pos h N p m v)
  pos _ u := div_nonneg
    (integral_nonneg (fun x => mul_nonneg (weight_pos h N p m v x).le (u x)))
    (partition_pos _ _ (weight_pos h N p m v)).le

def average (v : m < N) : C(Config G (A.S.side (m+1) p),ℝ) →ₗ[ℝ] C(Config G (A.S.side m p),ℝ) :=
  let W := weight h N p (m+1) v
  let D := weight h N p m v.le
  let T := A.levels.clock.op m p
  let β := A.β N p (m+1)
  let μ := YM.Wilson.prior G (A.S.side (m+1) p)
  let s := A.levels.transition_mass m p β
  { toFun := fun F => ⟨fun V => T.push β (W * F) V / D V,
      (push_continuous T s (int_cont μ (W*F))).div D.continuous
        (fun V => (weight_pos h N p m v.le V).ne')⟩
    map_add' := by
      intro F H
      ext V
      simp only [ContinuousMap.coe_mk,ContinuousMap.add_apply,mul_add,
        ContinuousMap.coe_add]
      rw [StepData.push_add s _ _ (int_cont μ (W*F)) (int_cont μ (W*H)),Pi.add_apply,add_div]
    map_smul' := by
      intro r F
      ext V
      simp only [ContinuousMap.coe_mk,ContinuousMap.smul_apply,StepData.push,ContinuousMap.mul_apply,
        RingHom.id_apply,smul_eq_mul,mul_left_comm _ r,integral_const_mul,mul_div_assoc] }

variable (v : m < N)

theorem weighted (F : C(Config G (A.S.side (m+1) p),ℝ)) (V) :
    weight h N p m v.le V * average h N p m v F V =
      (A.levels.clock.op m p).push (A.β N p (m+1)) (weight h N p (m+1) v * F) V :=
  mul_div_cancel₀ _ (weight_pos h N p m v.le V).ne'

theorem average_one : average h N p m v 1 = 1 := by
  ext V
  apply mul_left_cancel₀ (weight_pos h N p m v.le V).ne'
  rw [weighted,ContinuousMap.one_apply,mul_one,mul_one]
  exact congrFun (h.steps N p m v).1.symm V

theorem average_nonneg (F : C(Config G (A.S.side (m+1) p),ℝ)) (a : ∀ U, 0 ≤ F U) (V) :
    0 ≤ average h N p m v F V := by
  apply nonneg_of_mul_nonneg_right _ (weight_pos h N p m v.le V)
  rw [weighted]
  apply integral_nonneg
  intro U
  exact mul_nonneg ((A.levels.transition_mass ..).positive U V)
    (mul_nonneg (weight_pos h N p (m+1) v U).le (a U))

theorem state_formula (w : m ≤ N) (F : C(Config G (A.S.side m p),ℝ)) :
    partition G (A.S.side N p) (A.β N p N) * (state h N p m w).mean F =
      ∫ V, weight h N p m w V * F V ∂YM.Wilson.prior G (A.S.side m p) := by
  rw [← A.partition_eq h N p m w]
  exact mean_scaled _ _ (weight_pos h N p m w) F

theorem conserved (F : C(Config G (A.S.side (m+1) p),ℝ)) :
    (state h N p m v.le).mean (average h N p m v F) = (state h N p (m+1) v).mean F := by
  apply mul_left_cancel₀ (YM.Wilson.partition_pos (G:=G) (n:=A.S.side N p) (A.β N p N)).ne'
  rw [state_formula,state_formula]
  simp only [weighted]
  rw [StepData.push_integral (A.levels.transition_mass ..) _ (int_cont _ _)]
  rfl

def channel : MarkovAverage.Channel (state h N p (m+1) v) (state h N p m v.le) :=
  ⟨average h N p m v,average_one h N p m v,average_nonneg h N p m v,conserved h N p m v⟩

variable (w : m ≤ N)

abbrev coarse := MarkovAverage.down (N:=N) (A:=fun i => Config G (A.S.side i p))
  (state h N p) (channel h N p) w

theorem coarse_top (F : C(Config G (A.S.side N p),ℝ)) :
    (coarse h N p N le_rfl).op F = F := by
  rw [coarse,down_top]
  rfl

theorem coarse_step (F : C(Config G (A.S.side N p),ℝ)) :
    (coarse h N p m v.le).op F =
      average h N p m v ((coarse h N p (m+1) v).op F) := by
  rw [coarse,down_step _ _ v]
  rfl

def residue (F H : C(Config G (A.S.side N p),ℝ)) :=
  MarkovAverage.layer (N:=N) (A:=fun i => Config G (A.S.side i p))
    (state h N p) (channel h N p) F H

theorem covariance_split (F H : C(Config G (A.S.side N p),ℝ)) :
    let P := coarse h N p m w
    (state h N p N le_rfl).variance.pair F H =
      (state h N p m w).variance.pair (P.op F) (P.op H) +
      ∑ i ∈ Finset.Ico m N, residue h N p F H i :=
  decomposition (A:=fun i => Config G (A.S.side i p)) (state h N p) (channel h N p) w F H

theorem residue_bound (F H : C(Config G (A.S.side N p),ℝ)) :
    let P := coarse h N p m w
    ∑ i ∈ Finset.Ico m N, |residue h N p F H i| ≤
      √(P.error.pair F F) * √(P.error.pair H H) :=
  variation (A:=fun i => Config G (A.S.side i p)) (state h N p) (channel h N p) w F H

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.coarse_step
#print axioms WilsonPublicCheck.Blocking.covariance_split
#print axioms WilsonPublicCheck.Blocking.residue_bound
