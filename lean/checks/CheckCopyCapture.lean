import checks.CheckWallPlaquettes
import checks.CheckWallFrontier

/-!
# The Wilson gap test as finite sums of product Haar integrals

The exponent counts incident plaquettes. Once the slab is chosen,
there are no detector coefficients to search for. All boxes retain
the same fraction loss, without a uniform bound on the copy count.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory UnsolvedTargets UnsolvedTargets.Infrared MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace SideMirror
variable {g : GaugeGroup} {l : ℕ+} (ν : Measure g.image) [IsProbabilityMeasure ν]
  (β : ℝ) (L : ℕ) (σ : Equiv.Perm Axis) (z : Site l) (T : ℕ)
  (f : C(Configuration g l,ℂ))

def copies :=
  let A := (front l (2*L) ∪ walls l (2*L)) ∩ (coordinates σ z ⁻¹' walls l T)
  WallPlaquettes.trial ν β (commonLinks L A) (oddPart L (f.comp (restore σ z g)))

theorem copies_bounds [ν.IsHaarMeasure] :
    8 * oddScore ν β L σ z T f ≤ 9 * copies ν β L σ z T f ∧
    copies ν β L σ z T f ≤ oddScore ν β L σ z T f := by
  unfold oddScore copies
  exact WallPlaquettes.certified ν β _ _

end SideMirror

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

def copySlab (D ε : ℝ) (x : Box) : Prop := by
  have := M.run.family.probability
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let R := (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
  let σ := Equiv.swap timeAxis i.val
  exact ∃ w : ℕ, 0 < w ∧ (2*(w:ℝ))^2 ≤ D * stamp x.1 ∧
    ∃ y, ε*(2*M.unitLoss i.val x) ≤ copies C.haar (C.beta b.2 m) (w*R) σ y T F

variable {D ε : ℝ} {x : Box}

theorem to_copies (h : M.captured i.property D ε x) : M.copySlab i D (8*ε/9) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨w,b,k,y,e⟩ := h
  refine ⟨w,b,k,y,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 9),mul_comm _ 9,mul_assoc]
  exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 8)).trans
    (copies_bounds _ _ _ _ _ _ _).1

theorem of_copies (h : M.copySlab i D ε x) : M.captured i.property D ε x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨w,b,k,y,e⟩ := h
  exact ⟨w,b,k,y,e.trans (copies_bounds _ _ _ _ _ _ _).2⟩

theorem copies_gap (d : 0 < D) (p : 0 < ε) (h : ∃ᶠ x in late, M.copySlab i D ε x) :
    let C := WallVisibility.constant D ε
    0 < 1/(1080000000*C^2) ∧ Disjoint M.spectrum (Ioo 0 (1/(1080000000*C^2))) :=
  M.visibility_gap i (WallVisibility.constant_pos d ε)
    (((M.late_capture i D ε).mpr (h.mono fun _ => M.of_copies i)).mono fun _ => WallVisibility.fixed d p)

end MatchedModel

def CopyCapture :=
  ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧
    ∃ᶠ x in late, M.copySlab i D ε x

theorem copy_capture_iff : WilsonLocalization ↔ CopyCapture := by
  constructor
  · intro h G
    obtain ⟨M,i,D,ε,d,p,q⟩ := h G
    exact ⟨M,i,D,8*ε/9,d,by positivity,((M.late_capture i D ε).mp q).mono fun _ => M.to_copies i⟩
  intro h G
  obtain ⟨M,i,D,ε,d,p,q⟩ := h G
  exact ⟨M,i,D,ε,d,p,(M.late_capture i D ε).mpr (q.mono fun _ => M.of_copies i)⟩

theorem matched_of_copies (h : CopyCapture) : MatchedGap :=
  matched_of_localization (copy_capture_iff.mpr h)

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.copies
#print axioms WilsonPublicCheck.SideMirror.copies_bounds
#print axioms WilsonPublicCheck.MatchedModel.copySlab
#print axioms WilsonPublicCheck.MatchedModel.to_copies
#print axioms WilsonPublicCheck.MatchedModel.of_copies
#print axioms WilsonPublicCheck.MatchedModel.copies_gap
#print axioms WilsonPublicCheck.CopyCapture
#print axioms WilsonPublicCheck.copy_capture_iff
#print axioms WilsonPublicCheck.matched_of_copies
