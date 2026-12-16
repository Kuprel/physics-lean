import FromAxioms.BinaryDiscrimination
import FromAxioms.ControlAssumptions

/-!
# Can binary probabilities distinguish different bit sectors?

The uniqueness of the probability-one face makes the boundary pure.
In dimension greater than one the boundary is connected. Even allowing
a different experiment for each pair, distinguishable sectors then need
arbitrarily small probability gaps somewhere on this boundary.
-/
namespace FromAxioms.SectorReadings
noncomputable section
open Set Metric Symmetries Reconstruction

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Set V} (label : V → I)

/-- A local resolution at a pure state. It can depend on the preparation,
and the test witnessing it can depend on both preparations. -/
def Resolved (S : Set V) (label : V → I) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∃ ε : ℝ, 0 < ε ∧
    ∀ y ∈ S.extremePoints ℝ, label y ≠ label x →
      ∃ f : V →ᵃ[ℝ] ℝ, MapsTo f S (Icc 0 1) ∧ ε ≤ |f y - f x|

/-- All affine probability tests have the same local bound, even if
there is no compactness hypothesis on the collection of apparatuses. -/
theorem uniform (inside : (interior S).Nonempty) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : V, dist y x < δ →
      ∀ f : V →ᵃ[ℝ] ℝ, MapsTo f S (Icc 0 1) → |f y - f x| < ε := by
  obtain ⟨c,hc⟩ := inside
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let t := ε / 2
  have ht : 0 < t := half_pos pos
  refine ⟨t*r,mul_pos ht hr,?_⟩
  intro x y close f valid
  let v := t⁻¹ • (y - x)
  have hv : c + v ∈ S := by
    apply sub
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht),inv_mul_lt_iff₀ ht,← dist_eq_norm]
    exact close
  have hc' := valid (show c ∈ S from sub (mem_ball_self hr))
  have hv' := valid hv
  have diff : |f (c + v) - f c| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hv'.1,hc'.2],by linarith [hv'.2,hc'.1]⟩
  have eq : f y - f x = t * (f (c + v) - f c) := by
    have step (a b : V) : f.linear (a - b) = f a - f b := f.linearMap_vsub a b
    rw [← step,← step,add_sub_cancel_left]
    change _ = t • f.linear v
    rw [← map_smul,smul_inv_smul₀ ht.ne']
  rw [eq,abs_mul,abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left diff ht.le).trans_lt (by rw [mul_one]; exact half_lt_self pos)

/-- This uses only the geometry and the unique sure-yes property.
There is no transitivity or Bloch-ball premise. -/
theorem connected [FiniteDimensional ℝ V] (shape : FiniteShape S) (mix : Convex ℝ S)
    (yes : BitAxioms.SureYesIsUnique S) (dim : 1 < Module.finrank ℝ V) :
    IsPreconnected (S.extremePoints ℝ) := by
  let _ : Nontrivial V := Module.finrank_pos_iff.mp (Nat.zero_lt_of_lt dim)
  have eq : S.extremePoints ℝ = frontier S := by
    refine Subset.antisymm ?_ (Ball.frontier_pure_of_faces_points S mix shape.1.isClosed
      shape.2 (BitAxioms.no_two_best_states S shape.1 shape.2 yes))
    rw [shape.1.isClosed.frontier_eq]
    exact subset_sdiff.mpr ⟨extremePoints_subset,(disjoint_interior_extremePoints S).symm⟩
  obtain ⟨h,_,_,sphere⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall mix shape.2 shape.1.isBounded
  rw [eq,← h.isPreconnected_image,sphere]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank dim) _ _

theorem single (inside : (interior S).Nonempty) (pure : IsPreconnected (S.extremePoints ℝ))
    (read : Resolved S label) : ConstantLabel (S.extremePoints ℝ) label := by
  let _ : PreconnectedSpace ↥(S.extremePoints ℝ) :=
    isPreconnected_iff_preconnectedSpace.mp pure
  have localRead : IsLocallyConstant (fun x : S.extremePoints ℝ => label x) := by
    intro s
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨ε,pos,gap⟩ := read x x.property
    obtain ⟨δ,hd,bound⟩ := uniform inside pos
    refine ⟨δ,hd,?_⟩
    intro y hy
    have eq : label y = label x := by
      by_contra ne
      obtain ⟨f,valid,ge⟩ := gap y y.property ne
      exact (bound x y hy f valid).not_ge ge
    change label y ∈ s
    rw [eq]
    exact hx
  intro x hx y hy
  exact localRead.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

/-- An explicit obstruction to inferring the prescribed label from tests.
At one fixed pure point a different label cannot be reliably detected,
even by searching over all admissible affine binary rules. -/
theorem unresolved (inside : (interior S).Nonempty) (pure : IsPreconnected (S.extremePoints ℝ))
    (split : ¬ ConstantLabel (S.extremePoints ℝ) label) :
    ∃ x ∈ S.extremePoints ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ S.extremePoints ℝ, label y ≠ label x ∧
        ∀ f : V →ᵃ[ℝ] ℝ, MapsTo f S (Icc 0 1) → |f y - f x| < ε := by
  have h : ¬ Resolved S label := fun r => split (single label inside pure r)
  unfold Resolved at h
  push Not at h
  exact h

/-- In a one-dimensional chart the two extreme preparations exhaust
the boundary. This handles the classical bit without assuming a dimension
bound derived later in the reconstruction. -/
theorem line [FiniteDimensional ℝ V] (shape : FiniteShape S) (mix : Convex ℝ S)
    (dim : Module.finrank ℝ V ≤ 1) {a b : V} (ha : a ∈ S.extremePoints ℝ)
    (hb : b ∈ S.extremePoints ℝ) (ne : a ≠ b) :
    ∀ x ∈ S.extremePoints ℝ, x = a ∨ x = b := by
  let _ : Nontrivial V := ⟨a,b,ne⟩
  have one : Module.finrank ℝ V = 1 := dim.antisymm Module.finrank_pos
  obtain ⟨h,_,_,sphere⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall mix shape.2 shape.1.isBounded
  have norm (x) (hx : x ∈ S.extremePoints ℝ) : ‖h x‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm,← sphere,shape.1.isClosed.frontier_eq]
    exact mem_image_of_mem _ ⟨hx.1,Set.disjoint_left.mp
      (disjoint_interior_extremePoints S).symm hx⟩
  have na : h a ≠ 0 := norm_ne_zero_iff.mp (by rw [norm a ha]; exact one_ne_zero)
  have signs (x) (hx : x ∈ S.extremePoints ℝ) : x = a ∨ h x = -h a := by
    obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' (h a) na).mp one (h x)
    have he := norm x hx
    rw [← ht,norm_smul,norm a ha,mul_one,Real.norm_eq_abs] at he
    rcases (abs_eq zero_le_one).mp he with rfl|rfl
    · left
      exact h.injective (ht.symm.trans (one_smul _ _))
    · right
      exact ht.symm.trans (neg_one_smul _ _)
  intro x hx
  exact (signs x hx).imp id fun eq =>
    h.injective (eq.trans ((signs b hb).resolve_left ne.symm).symm)

/-- A test gap and one pair of different pure states in the same sector
suffice in every dimension. In dimension ≥ 2 the pair premise drops out. -/
theorem from_pair [FiniteDimensional ℝ V] (shape : FiniteShape S) (mix : Convex ℝ S)
    (yes : BitAxioms.SureYesIsUnique S) (read : Resolved S label)
    {a b : V} (ha : a ∈ S.extremePoints ℝ) (hb : b ∈ S.extremePoints ℝ)
    (ne : a ≠ b) (eq : label a = label b) : ConstantLabel (S.extremePoints ℝ) label := by
  rcases lt_or_ge 1 (Module.finrank ℝ V) with dim|dim
  · exact single label shape.2 (connected shape mix yes dim) read
  have agree (x) (hx : x ∈ S.extremePoints ℝ) : label x = label b := by
    rcases line shape mix dim ha hb ne x hx with rfl|rfl
    · exact eq
    · rfl
  exact fun x hx y hy => (agree x hx).trans (agree y hy).symm

open StateCount Laboratory

/-- The resolution input concerns sector labels alone. Uniqueness of
the sure-yes state follows from the family's readout and omission rules. -/
theorem laboratory [FiniteDimensional ℝ V] {F : ℕ → StateCount.System}
    {T : Tomography F} {L : Labs T} (C : WeightedChart (F 2) S) (D : Dynamics L)
    (shape : FiniteShape S) (a12 : SourceNode.A12 (observed D 2))
    (cal : UnitOnBase (L.tests 2).weight C)
    (rem : TestExtension.Subspaces (observed D)) (read : Resolved S label)
    (move : ∃ a ∈ S.extremePoints ℝ, ∃ b ∈ S.extremePoints ℝ, a ≠ b ∧ label a = label b) :
    ConstantLabel (S.extremePoints ℝ) label := by
  obtain ⟨a,ha,b,hb,ne,eq⟩ := move
  have yes := BinaryDiscrimination.sure_yes D C a12 cal rem
  exact from_pair label shape (convex_of_image (A := F 2) C.coords C.image) yes read ha hb ne eq

end
end FromAxioms.SectorReadings
