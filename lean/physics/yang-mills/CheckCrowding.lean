import CheckTrigger
import CheckAdjointDecay

/-!
# Concentration of the number of flags at a fixed Wilson layer

One coordinate plane suffices. The positive constant is allowed
to depend on the layer and the detector, and is independent of
both the cutoff and the period.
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

def frequency (D : History G) (m : ℕ) (a : ℝ) :=
  exp (-(bondCost D m+2*a)) * detects G (D.levels.budget m).threshold a

theorem frequency_pos (d : 0 < detects G (D.levels.budget m).threshold a) :
    0 < frequency D m a := mul_pos (exp_pos _) d

theorem frequency_le (D : History G) (m : ℕ) (z : 0 < a) :
    frequency D m a < 1 := by
  have h := cost_pos D m
  exact lt_of_le_of_lt (mul_le_of_le_one_right (exp_pos _).le (detects_le ..))
    (exp_lt_one_iff.mpr (by linarith))

theorem face_product (h : D.Selected) (v : m < N) (z : 0 < a) (p : ℕ) :
    let R := D.rep N p m
    (∫ U, (∏ x, detector G (D.S.side m p) R.p.threshold a x U) * R.eval U
      ∂YM.Wilson.prior G (D.S.side m p)) ≤
      (1-frequency D m a)^Fintype.card (Site (D.S.side m p)) *
        ∫ U, R.eval U ∂YM.Wilson.prior G (D.S.side m p) := by
  intro R
  let l := D.S.side m p
  have y := h.represents N p m v.le
  have c (i : Bond l) : LocalCost (law h N p m v) {i} (bondCost D m) := by
    simpa using local_cost h N p m v {i}
  have : IsProbabilityMeasure (YM.Wilson.prior G l) := inferInstance
  have : (YM.Wilson.prior G l).IsMulLeftInvariant := inferInstance
  have e := plane_bound (YM.Lattice.step (S := Per l)) flagPlane G.probHaar
    (YM.Wilson.prior G l) (face_steps (D.S.side_four m p)).2 prior_bond
    (law_positive h N p m v) c (F := trigger G (D.levels.budget m).threshold a)
    (fun u => (trigger_range _ (D.levels.budget m).threshold_pos.le z.le u).1)
    (fun u => (trigger_range _ (D.levels.budget m).threshold_pos.le z.le u).2) z.le
    (sub_nonneg.mpr (frequency_le D m z).le) Finset.univ
  rw [Finset.card_univ] at e
  rw [show R.p = _ from y.vac]
  exact e

def sites (c : Side) : ℝ := Fintype.card (Site c)

theorem crowd_laplace (h : D.Selected) (v : m < N) (z : 0 < a)
    {F : Config G (D.S.side m p) → ℝ} (i : Envelope F)
    (b : ∀ U, F U ≤ exp (-a * (flags (D.rep N p m).p.threshold U).card)) :
    let R := D.rep N p m
    let μ := YM.Wilson.prior G (D.S.side m p)
    (∫ U, F U * R.eval U ∂μ) ≤
      exp (-frequency D m a * sites (D.S.side m p)) * ∫ U, R.eval U ∂μ := by
  intro R μ
  let k := D.S.side m p
  let t := R.p.threshold
  let P := detector G k t a
  have e := face_product h v z p
  have j (U) := (b U).trans (detector_product t R.p.threshold_pos.le z.le U)
  have l := (R.envelope (h.represents N p m v.le).good)
  have g : Continuous (fun U => (∏ x, P x U) * R.eval U) :=
    (continuous_finsetProd Finset.univ (fun x _ => (P x).continuous)).mul (law_continuous h N p m v)
  have u := g.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have f := integral_mono ((i.mul l).integrable μ) u
    (fun U => mul_le_mul_of_nonneg_right (j U) (law_positive h N p m v U).le)
  apply (f.trans e).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun U => (law_positive h N p m v U).le))
  rw [sites,mul_comm (-frequency D m a),exp_natCast_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (frequency_le D m z).le)
  linarith only [add_one_le_exp (-frequency D m a)]

def few (R : Rep G c) (b : ℝ) :=
  {U : Config G c | ((flags R.p.threshold U).card:ℝ) ≤ b}

theorem few_bound (h : D.Selected) (v : m < N) (z : 0 < a) (p : ℕ) (b : ℝ) :
    representedProbability (D.rep N p m) (few (D.rep N p m) b) ≤
      exp (a*b - frequency D m a * sites (D.S.side m p)) := by
  let R := D.rep N p m
  let μ := YM.Wilson.prior G (D.S.side m p)
  let E := few R b
  have q : MeasurableSet E := flag_event _ (fun J => (J.card : ℝ) ≤ b)
  let F := E.indicator (fun _ => exp (-a*b))
  have e : Envelope F := by
    exact (Envelope.const _).piece q (Envelope.const _)
  have t (U) : F U ≤ exp (-a*(flags R.p.threshold U).card) := by
    by_cases f : U ∈ E
    · rw [show F U = _ from Set.indicator_of_mem f _,exp_le_exp]
      exact mul_le_mul_of_nonpos_left (show ((flags R.p.threshold U).card:ℝ) ≤ b from f)
        (neg_nonpos.mpr z.le)
    rw [show F U = 0 from Set.indicator_of_notMem f _]
    exact (exp_pos _).le
  have y := crowd_laplace h v z e t
  have g : (fun U => F U * R.eval U) = fun U => exp (-a*b) * E.indicator R.eval U := by
    funext U
    by_cases k : U ∈ E <;> simp [F,k]
  change (∫ U, F U * R.eval U ∂μ) ≤ _ at y
  rw [g,integral_const_mul,integral_indicator q,neg_mul,exp_neg,inv_mul_eq_div,
    div_le_iff₀ (exp_pos _)] at y
  have l : 0 < ∫ U, R.eval U ∂μ :=
    WilsonResampling.partition_pos μ (law h N p m v) (law_positive h N p m v)
  rw [representedProbability,div_le_iff₀ l,sub_eq_add_neg,exp_add,← neg_mul]
  exact y.trans_eq (by ring)

theorem flag_fraction (h : D.Selected) (s : G.Simple) :
    ∀ᶠ m in atTop, ∃ b : ℝ, 0 < b ∧ ∀ N p, m < N →
      let R := D.rep N p m
      let L := sites (D.S.side m p)
      representedProbability R (few R (b*L)) ≤ exp (-b*L) := by
  filter_upwards [eventually_detects D s] with m t
  refine ⟨frequency D m 1/2,half_pos (frequency_pos (t 1 one_pos)),?_⟩
  intro N p v R L
  apply (few_bound h v one_pos p _).trans_eq
  congr 1
  ring

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.face_product
#print axioms WilsonPublicCheck.Blocking.crowd_laplace
#print axioms WilsonPublicCheck.Blocking.few_bound
#print axioms WilsonPublicCheck.Blocking.flag_fraction
