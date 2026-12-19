import physics.ControlAssumptions
import physics.OrderedLaboratories

open Theory.OperationalProperties

/-!
# Sector labels on the measured bit

A1, BitCoordinates and A6 turn distinct preparations into distinct pure points
somewhere in the finite probability chart. This lets us test PureTransport
on the original bit without guessing its shape or its controls.
-/
namespace Theory.BitSectors
noncomputable section
open Set Axioms ControlAssumptions StateFromTests ModelOperations

section Observed
variable {S B J T U : Type*} (E : Experiment S B J T U) {n : ℕ}
  (tests : Fin n → U) {G : Type*} [Group G]
  (ρ : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))

/-- No dimension or shape assumption on the calibrated chart. -/
theorem pure_iff (h1 : A1 (BitGeometry.tables E)) (h7 : Axioms.BitCoordinates E tests)
    (h8 : Axioms.A6 E tests) :
    ((range (coords E tests)).extremePoints ℝ).Subsingleton ↔ Subsingleton B := by
  constructor
  · intro h
    have eq := closure_convexHull_extremePoints (BitGeometry.compact E tests h8)
      (BitGeometry.convex E tests h1)
    rw [(h.convex (𝕜 := ℝ)).convexHull_eq,h.isClosed.closure_eq] at eq
    rw [eq] at h
    exact ⟨fun x y => h7.1 (h (mem_range_self x) (mem_range_self y))⟩
  · intro h x hx y hy
    obtain ⟨b,rfl⟩ := hx.1
    obtain ⟨c,rfl⟩ := hy.1
    rw [h.elim b c]

/-- Even if the actual device group is transitive, assigning each
pure probability vector its own label meets the weaker sectorwise rule. No other experiment
or control, including the operator range in ClosedControls, changes. -/
theorem distinct (h1 : A1 (BitGeometry.tables E))
    (h7 : Axioms.BitCoordinates E tests) (h8 : Axioms.A6 E tests) :
    Sectorwise ρ (range (coords E tests)) id ∧ ¬Single (range (coords E tests)) id := by
  letI := h7.2
  apply separated
  rw [pure_iff E tests h1 h7 h8]
  exact not_subsingleton _

/-- If the assignment extends continuously and discretely to mixtures,
A1 alone forces the prescribed label to be constant. -/
theorem continuous_label {I : Type*} [TopologicalSpace I] [TotallyDisconnectedSpace I]
    (label : (Fin n → ℝ) → I) (h1 : A1 (BitGeometry.tables E))
    (cont : ContinuousOn label (range (coords E tests))) :
    Single (range (coords E tests)) label := by
  intro x hx y hy
  exact ((BitGeometry.convex E tests h1).isPreconnected.image label cont).subsingleton
    (mem_image_of_mem _ hx.1) (mem_image_of_mem _ hy.1)

end Observed

section Devices
variable {V G I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] [TopologicalSpace G] (ρ : G →* (V →L[ℝ] V))

/-- PureTransport uses paths in the operator image. Giving a realization the
discrete topology preserves all the operator data, yet rules out
lifting whenever a transport path actually moves a state. -/
theorem disconnected [TotallyDisconnectedSpace G] {K : Set V}
    (h11 : PureTransport ρ K) {x y : V} (hx : x ∈ K.extremePoints ℝ)
    (hy : y ∈ K.extremePoints ℝ) (ne : x ≠ y) :
    ¬Lifts ρ := by
  intro lifts
  obtain ⟨u,hu,move⟩ := h11 x hx y hy
  obtain ⟨g,⟨p⟩,rep⟩ := lifts u hu
  have id : 1 = g := (isPreconnected_range p.continuous).subsingleton
    ⟨0,p.source⟩ ⟨1,p.target⟩
  rw [← rep,← id,map_one] at move
  exact ne move

end Devices

section Omissions
open OrderedLaboratories PartOnePremises BitTestLimits
variable {X W V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
  (L : Operations V) (R : Operations W) (C : W →ₗ[ℝ] ℝ × X) (K : Set X)

/-- It suffices to have the OmissionFace embedding for one representative of
each sure-yes face up to physically allowed changes. -/
theorem one_level (single : L.states.Subsingleton) (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)
    (faceEmbedding : OmissionFace L R p j)
    (cal : C '' R.states = (fun v => ((1:ℝ),v)) '' K)
    (access : ∀ e ∈ R.effects, (∃ x ∈ R.states, e x = 0) →
      (∃ y ∈ R.states, e y = 1) → ∃ g ∈ R.changes, InjOn g R.states ∧
        ∀ x ∈ R.states, e x = 1 → p (g x) = 0) :
    SureYesIsOneLevel K (measured R C) := by
  rintro m ⟨e,he,read⟩ ⟨z,hz,no⟩ x ⟨hx,yes⟩ y ⟨hy,also⟩
  obtain ⟨a,ha,ea⟩ := cal.symm.subset (mem_image_of_mem _ hz)
  obtain ⟨b,hb,eb⟩ := cal.symm.subset (mem_image_of_mem _ hx)
  obtain ⟨c,hc,ec⟩ := cal.symm.subset (mem_image_of_mem _ hy)
  have na : e a = 0 := by rw [read a ha,ea]; exact no
  have yb : e b = 1 := by rw [read b hb,eb]; exact yes
  have yc : e c = 1 := by rw [read c hc,ec]; exact also
  obtain ⟨g,hg,inj,send⟩ := access e he ⟨_,ha,na⟩ ⟨_,hb,yb⟩
  have face := single.image j
  rw [faceEmbedding.2] at face
  have stay := (R.onto g hg).subset
  have same := inj hb hc (face ⟨stay (mem_image_of_mem _ hb),send b hb yb⟩
    ⟨stay (mem_image_of_mem _ hc),send c hc yc⟩)
  exact congrArg Prod.snd (eb.symm.trans ((congrArg C same).trans ec))

end Omissions
end
end Theory.BitSectors
