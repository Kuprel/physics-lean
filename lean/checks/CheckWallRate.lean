import checks.CheckWallOddStride
import math.WallSharp

/-!
# Improved energy and spectral lower bounds from U24

Let C be the coefficient in the variable-width test. Its signal
forces 27m/5 to be at least 1/C². The argument passes through
arbitrarily long finite rows in the ordered limits.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open SideMirror UnsolvedTargets.Infrared WallBessel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

theorem odd_rows : rows (M.wallTable i) (fun x => 2*M.unitBend i.val x) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  intro D _
  change ∀ᶠ x in lateBoxes, _
  filter_upwards [vis,M.block_room 1 D] with x v room
  rintro N w b q u _ ⟨y,rfl⟩ g
  have eq : (2*((N*w:ℕ):ℝ))^2 ≤ D*stamp x.1 := by
    rw [Nat.cast_mul,mul_left_comm]
    exact u
  have r := room _ eq
  rw [one_mul,Nat.mul_assoc] at r
  have k := M.raw_formula x.2 i.property x.1 1
  have t := M.raw_formula x.2 i.property x.1 (2*1)
  rw [M.grid_twice] at t
  norm_num only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_one] at k t
  simp only [wallTable,unitBend,unitLoss,k,t]
  exact gradient_stride M.run.family.haar _ _ (Equiv.swap timeAxis i.val) y
    (even_period M.data.trajectory _ _) (M.unit_grid _ i.property) b q r v g

variable {C : ℝ}

theorem long_row_reading (c : 0 < C) (a : ∃ᶠ x in late, WallVisibility.visible (M.wallTable i) C x)
    {K : ℕ} (p : 0 < K) : M.ThreeReadings i.val (remain K ^ 2 / C^2) := by
  have s := a.and_eventually (WallBessel.quantitative (M.odd_rows i) c p)
  apply s.mono
  intro x h
  have b := h.2 h.1
  change remain K ^ 2 / C^2 * (2*M.unitLoss i.val x) ≤ stamp x.1 * (2*M.unitBend i.val x) at b
  linarith only [b]

theorem visibility_energy (c : 0 < C)
    (a : ∃ᶠ x in late, WallVisibility.visible (M.wallTable i) C x) :
    5/(27*C^2) ≤ M.energyRate := by
  have w : 1^2/C^2 ≤ 27/5*M.energyRate := by
    apply le_of_tendsto ((remain_one.pow 2).div_const (C^2))
    filter_upwards [eventually_gt_atTop 0] with K u
    exact M.three_bound i.property (M.long_row_reading i c a u)
  field_simp at w ⊢
  linarith only [w]

theorem visibility_spectrum (c : 0 < C)
    (a : ∃ᶠ x in late, WallVisibility.visible (M.wallTable i) C x) :
    0 < 1/(43200000*C^2) ∧ Disjoint M.spectrum (Ioo 0 (1/(43200000*C^2))) := by
  have p : 0 < 5/(27*C^2) := by positivity
  have e := M.data.energy_gap p ((M.fast_iff p).mpr (M.visibility_energy i c a))
  rw [show 5/(27*C^2)/8000000 = 1/(43200000*C^2) by ring] at e
  exact ⟨by positivity,e⟩

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.odd_rows
#print axioms WilsonPublicCheck.MatchedModel.long_row_reading
#print axioms WilsonPublicCheck.MatchedModel.visibility_energy
#print axioms WilsonPublicCheck.MatchedModel.visibility_spectrum
