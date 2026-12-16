import FromAxioms.SectorContinuity
import FromAxioms.ObservableReconstruction

/-!
# Countably many prescribed labels and observable orbits

A10 makes the minimum distance to a fixed target attainable. As the
initial state varies this distance is continuous. The weaker sectorwise rule implies that it
takes at most one value per label, so on a connected pure boundary with
countably many labels its only value is zero.

Transitivity alone says nothing about the label of the endpoint.
Conservation on a single orbit suffices for that last step.
-/
namespace FromAxioms.CountableSectors
noncomputable section
open Set SourceNode Symmetries Reconstruction
open scoped NNReal

variable {V G I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V)) {S : Set V}

/-- The least distance attainable by a reversible control varies
continuously with the initial preparation. -/
theorem minimum (compact : IsCompact (range ρ)) (z : V) :
    ∃ d : V → ℝ, Continuous d ∧ ∀ x, ∃ g : G,
      d x = dist (ρ g x) z ∧ ∀ h : G, d x ≤ dist (ρ h x) z := by
  have best (x : V) : ∃ g : G, ∀ h : G, dist (ρ g x) z ≤ dist (ρ h x) z := by
    obtain ⟨_,⟨g,rfl⟩,low⟩ := compact.exists_isMinOn (range_nonempty ρ)
      (show Continuous (fun f : V →L[ℝ] V => dist (f x) z) from
        (continuous_id.clm_apply continuous_const).dist continuous_const).continuousOn
    exact ⟨g,fun h => low (mem_range_self h)⟩
  choose g low using best
  let d (x : V) := dist (ρ (g x) x) z
  refine ⟨d,?_,fun x => ⟨g x,rfl,low x⟩⟩
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuousOn continuous_id.continuousOn
  have pos : 0 ≤ B := (norm_nonneg _).trans (bound _ (mem_range_self (1 : G)))
  have step (x y : V) : d x - d y ≤ B * dist x y := by
    have h : dist (ρ (g y) x) (ρ (g y) y) ≤ B * dist x y :=
      ((ρ (g y)).lipschitz.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right (bound _ (mem_range_self (g y))) dist_nonneg)
    exact sub_le_iff_le_add.mpr ((low x (g y)).trans
      ((dist_triangle _ (ρ (g y) y) _).trans (add_le_add_left h _)))
  apply LipschitzWith.continuous (K := (⟨B,pos⟩ : ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨step x y,by rw [dist_comm]; exact step y x⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- Count the values of a function that factors through a label on K.
No topology on the labels is involved. -/
theorem count_values {K : Set V} (label : V → I) (few : (label '' K).Countable)
    (d : V → ℝ) (same : ∀ x ∈ K, ∀ y ∈ K, label x = label y → d x = d y) :
    (d '' K).Countable := by
  let _ := few.to_subtype
  have rep (i : label '' K) : ∃ x ∈ K, label x = i.val := i.property
  choose x hx eq using rep
  apply (countable_range (fun i => d (x i))).mono
  rintro _ ⟨y,hy,rfl⟩
  let i : label '' K := ⟨label y,mem_image_of_mem _ hy⟩
  exact ⟨i,same _ (hx i) y hy (eq i)⟩

variable [FiniteDimensional ℝ V] (shape : FiniteShape S) (stable : ∀ g, ρ g '' S ⊆ S)
  (label : V → I) (a10 : A10 ρ) (moveInSector : Sectorwise ρ S label)
  (few : (label '' S.extremePoints ℝ).Countable)

include shape stable a10 moveInSector few in
theorem transitive (connected : IsPreconnected (S.extremePoints ℝ))
    (x : V) (hx : x ∈ S.extremePoints ℝ) (z : V) (hz : z ∈ S.extremePoints ℝ) :
    ∃ g, ρ g x = z := by
  have inv := ObservableReconstruction.invariant ρ stable
  let _ := ObservableControls.compact ρ inv shape a10
  have compact := isCompact_iff_compactSpace.mpr
    (ObservableControls.identification ρ inv).symm.compactSpace
  obtain ⟨d,cont,best⟩ := minimum ρ compact z
  have le (u) (hu : u ∈ S.extremePoints ℝ) (v) (hv : v ∈ S.extremePoints ℝ)
      (eq : label u = label v) : d u ≤ d v := by
    obtain ⟨⟨_,g,rfl⟩,_,move⟩ := moveInSector u hu v hv eq
    obtain ⟨h,eh,_⟩ := best v
    have bound := (best u).choose_spec.2 (h * g)
    rw [map_mul] at bound
    change d u ≤ dist (ρ h (ρ g u)) z at bound
    change ρ g u = v at move
    rwa [move,← eh] at bound
  have small := count_values label few d fun u hu v hv eq =>
    (le u hu v hv eq).antisymm (le v hv u hu eq.symm)
  have eq : d x = d z := small.isTotallyDisconnected _ (Subset.refl _)
    (connected.image d cont.continuousOn) (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)
  obtain ⟨g,hg,_⟩ := best x
  have bound := (best z).choose_spec.2 1
  rw [map_one,one_apply_eq_self,dist_self] at bound
  exact ⟨g,dist_le_zero.mp (hg.symm.trans_le (eq.trans_le bound))⟩

/-- Only one preparation has to retain its label when moved. No
regularity of any label, even on pure states, is assumed. -/
def ConservedAtOne (S : Set V) (label : V → I) : Prop :=
  ∃ x ∈ S.extremePoints ℝ, ∀ g, label (ρ g x) = label x

include shape stable a10 moveInSector few in
theorem single (connected : IsPreconnected (S.extremePoints ℝ))
    (anchor : ConservedAtOne ρ S label) : ConstantLabel (S.extremePoints ℝ) label := by
  obtain ⟨a,ha,fix⟩ := anchor
  have all (x) (hx : x ∈ S.extremePoints ℝ) : label x = label a := by
    obtain ⟨g,rfl⟩ := transitive ρ shape stable label a10 moveInSector few connected a ha x hx
    exact fix g
  exact fun x hx y hy => (all x hx).trans (all y hy).symm

include shape stable a10 moveInSector few in
/-- A movable pair rules out the disconnected classical bit. -/
theorem from_pair (mix : Convex ℝ S) (yes : BitAxioms.SureYesIsUnique S)
    (anchor : ConservedAtOne ρ S label)
    {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (ne : x ≠ y) (same : label x = label y) : ConstantLabel (S.extremePoints ℝ) label :=
  single ρ shape stable label a10 moveInSector few
    (SectorContinuity.boundary ρ shape mix yes
      (ObservableReconstruction.invariant ρ stable) label moveInSector hx hy ne same) anchor

end
end FromAxioms.CountableSectors
