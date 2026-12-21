import checks.CheckSlabAsymptotic
import checks.CheckWallRate

/-!
# Every fixed square root budget loses some of the signal

For each matched model and axis there is a strict ceiling below one,
uniform in all allowed placements and late boxes. For a zero energy
rate even a fixed positive odd fraction is impossible. For a
positive rate the ceiling holds without requiring odd parity.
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
open SideMirror UnsolvedTargets.Infrared SlabDifference SlabReflection
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

theorem no_capture_zero {D ε : ℝ} (d : 0 < D) (p : 0 < ε) (u : M.energyRate = 0) :
    ∀ᶠ x in late, ¬ (M.wallTable i).captures D ε x := by
  apply not_frequently.mp
  intro h
  have c := WallVisibility.constant_pos d ε
  have a := M.visibility_energy i c (h.mono fun _ => WallVisibility.fixed d p)
  rw [u] at a
  exact not_lt_of_ge a (by positivity)

theorem ceiling {D : ℝ} (d : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ x in late, ¬ (M.wallTable i).captures D ε x := by
  rcases M.energyRate_nonneg.eq_or_lt with u|u
  · exact ⟨1/2,by norm_num,by norm_num,M.no_capture_zero i d (by norm_num) u.symm⟩
  obtain ⟨ε,p,l,r⟩ := M.loses_signal i d u
  exact ⟨ε,p,l,r.mono fun x t g => t (M.forget_parity i ((M.wall_exact i D ε x).mp g).2)⟩

theorem fraction_ceiling {D : ℝ} (d : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ x in late,
      0 < (M.wallTable i).total x ∧
      ∀ w : ℕ, 0 < w → (2*(w:ℝ))^2 ≤ D*stamp x.1 →
        ∀ s ∈ (M.wallTable i).scores x w, s < ε*(M.wallTable i).total x := by
  obtain ⟨ε,p,l,r⟩ := M.ceiling i d
  refine ⟨ε,p,l,?_⟩
  filter_upwards [r,M.unitLoss_pos i.property] with x t h
  have v : 0 < (M.wallTable i).total x := mul_pos (by norm_num : (0:ℝ) < 2) h
  refine ⟨v,fun w a e s b => lt_of_not_ge fun g => t ⟨v,w,a,e,s,b,g⟩⟩

theorem strict_fraction {D ε : ℝ} (d : 0 < D)
    (h : ∃ᶠ x in late, (M.wallTable i).captures D ε x) : ε < 1 := by
  obtain ⟨δ,_,l,v⟩ := M.fraction_ceiling i d
  obtain ⟨x,⟨p,w,a,e,s,b,g⟩,_,t⟩ := (h.and_eventually v).exists
  exact (lt_of_mul_lt_mul_right (g.trans_lt (t w a e s b)) p.le).trans l

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.no_capture_zero
#print axioms WilsonPublicCheck.MatchedModel.ceiling
#print axioms WilsonPublicCheck.MatchedModel.fraction_ceiling
#print axioms WilsonPublicCheck.MatchedModel.strict_fraction
