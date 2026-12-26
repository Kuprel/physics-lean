import math.BitTurns
import math.TwoOmissions

/-!
# From one bit to all finite unitary controls

A transitive supply of reversible unitary changes on the bit is enough
to start. At each larger dimension use extensions on two distinct
coordinate faces. The omitted coordinates can vary with the dimension.
-/
namespace Theory.ControlAscent
noncomputable section
open Matrix ModelOperations QuantumOperations QuantumCone UnitaryActions
open ControlOrientation MatrixInclusions FaceGeneration ControlDescent
open RegisterLocality FaceControls

variable {k : ℕ}

private theorem coordinate_image (i : Fin (k+1)) :
    ∃ j : Space k →ₗ[ℝ] Space (k+1), Inclusion j ∧ ⇑j '' (family k).states = face 1 i := by
  obtain ⟨U,hu,h⟩ := reindex (W := 1) (by simp) i 0
  obtain ⟨j,hj,im⟩ := orthogonal_image hu
  exact ⟨j,hj,im.trans h.symm⟩

/-- A geometric chart chosen solely from the matrix state sets. -/
def chart (i : Fin (k+1)) : Space k →ₗ[ℝ] Space (k+1) :=
  Classical.choose (coordinate_image i)

theorem chart_spec (i : Fin (k+1)) :
    Inclusion (chart i) ∧ ⇑(chart i) '' (family k).states = face 1 i :=
  Classical.choose_spec (coordinate_image i)

theorem face_eq (i : Fin (k+1)) :
    face 1 i = {y ∈ (family (k+1)).states | (basisReadout (k+1)).p i y = 0} := by
  simp only [face,conjTranspose_one,KadisonWigner.conjN_one,read_basis]

theorem two_indices (hk : 2 ≤ k) : ∃ i j : Fin (k+1), i ≠ j := by
  exact ⟨0,⟨1,by omega⟩,fun e => Nat.zero_ne_one (congrArg Fin.val e)⟩

variable {O : QuantumTheory.Family quantumSystem}

/-- The image condition determines the geometry of each chart. No
injectivity or choice of complex orientation is assumed. -/
def FacesAt (L : Operations (Space k)) (R : Operations (Space (k+1))) : Prop :=
  ∃ i j : Fin (k+1), i ≠ j ∧ ∀ l, l = i ∨ l = j →
    ∃ f : Space k →ₗ[ℝ] Space (k+1),
      ⇑f '' (family k).states = face 1 l ∧ Extends L R f

def Faces (O : QuantumTheory.Family quantumSystem) : Prop :=
  ∀ k, 2 ≤ k → FacesAt (O k) (O (k+1))

theorem inclusion_of_face {l : Fin (k+1)} {f : Space k →ₗ[ℝ] Space (k+1)}
    (im : ⇑f '' (family k).states = face 1 l) : Inclusion f :=
  (chart_spec l).1.of_image (im.trans (chart_spec l).2.symm)

theorem faces_of_standard (up : ∀ k, 2 ≤ k → ∃ i j : Fin (k+1), i ≠ j ∧
    ∀ l, l = i ∨ l = j → Extends (O k) (O (k+1)) (chart l)) : Faces O := by
  intro k hk
  obtain ⟨i,j,ne,ext⟩ := up k hk
  exact ⟨i,j,ne,fun l h => ⟨chart l,(chart_spec l).2,ext l h⟩⟩

theorem FacesAt.step {L : Operations (Space k)} {R : Operations (Space (k+1))}
    (up : FacesAt L R) (hk : 2 ≤ k) (small : L.states = (family k).states)
    (large : R.states = (family (k+1)).states) (all : (family k).changes ≤ L.changes) :
    (family (k+1)).changes ≤ R.changes := by
  obtain ⟨i,j,ne,lifts⟩ := up
  obtain ⟨f,im,ext⟩ := lifts i (.inl rfl)
  have first := on_face small large all (by simp) (inclusion_of_face im) im ext
  obtain ⟨h,image,up⟩ := lifts j (.inr rfl)
  obtain ⟨g,hg,test⟩ := TwoOmissions.generate hk (by simp) ne (inclusion_of_face image) image
  apply (test R large first).mpr
  unfold UnitaryLifts.Lift
  rw [← small]
  exact up g (all hg)

/-- A target of size n needs only the intervening dimensions. -/
theorem turns_to {n : ℕ} (hn : 2 ≤ n)
    (states : ∀ k, 2 ≤ k → k ≤ n → (O k).states = (family k).states)
    (bit : (family 2).changes ≤ (O 2).changes)
    (cover : ∀ k, 2 ≤ k → k < n → FacesAt (O k) (O (k+1))) :
    (family n).changes ≤ (O n).changes := by
  induction n, hn using Nat.le_induction with
  | base => exact bit
  | succ k hk ih =>
    exact (cover k hk (Nat.lt_succ_self k)).step hk (states k hk (Nat.le_succ k))
      (states _ (by omega) le_rfl)
      (ih (fun m hm le => states m hm (by omega)) (fun m hm lt => cover m hm (by omega)))

theorem turns (states : DensityStates O) (bit : Motion (O 2)) (cover : Faces O) :
    AllTurns O := by
  intro k hk
  by_cases e : k = 1
  · subst k
    apply PhasePairs.generate le_rfl
    intro _ _ i j ne
    exact (ne (Subsingleton.elim i j)).elim
  exact turns_to (by omega) (fun m _ _ => states m (by omega)) (BitTurns.generate bit)
    (fun m hm _ => cover m hm)

theorem one_level (states : DensityStates O) (bit : Motion (O 2)) (cover : Faces O) :
    (O 1).changes = (family 1).changes :=
  le_antisymm ((MatrixSymmetries.maximal (states 1 le_rfl)).trans MatrixSymmetries.one_level.le)
    (turns states bit cover 1 le_rfl)

/-- A choice at arbitrary capacity is needed only once for ruling
out extra changes. The one-level case has only the identity. -/
theorem extensions (states : DensityStates O) (bit : Motion (O 2)) (cover : Faces O) :
    Extensions O := by
  intro k hk
  by_cases one : k = 1
  · subst k
    have h := (chart_spec (0 : Fin 2)).1
    refine ⟨chart 0,h,fun g hg => ?_⟩
    rw [one_level states bit cover] at hg
    obtain ⟨f,hf,e⟩ := h.extend (by decide) g hg
    rw [← states _ hk] at e
    exact ⟨f,BitTurns.generate bit hf,e⟩
  obtain ⟨i,_,_,up⟩ := cover k (by omega)
  obtain ⟨f,im,ext⟩ := up i (.inl rfl)
  exact ⟨f,inclusion_of_face im,ext⟩

theorem exact_of_cofinal (states : DensityStates O) (bit : Motion (O 2)) (cover : Faces O)
    (idle : CofinalIdle O) : Exact O :=
  exact_of_idle states (extensions states bit cover) idle (turns states bit cover)

private def preserving (S : Set (Space (k+1))) : Operations (Space (k+1)) where
  states := (family (k+1)).states
  effects := (family (k+1)).effects
  valid := (family (k+1)).valid
  changes := {
    carrier := {f | f ∈ (family (k+1)).changes ∧ ⇑f '' S = S}
    one_mem' := ⟨(family (k+1)).changes.one_mem,Set.image_id _⟩
    mul_mem' := by
      rintro f g ⟨a,h⟩ ⟨b,e⟩
      refine ⟨(family (k+1)).changes.mul_mem a b,?_⟩
      change (⇑f ∘ ⇑g) '' S = S
      rw [Set.image_comp,e,h] }
  onto := fun f h => (family (k+1)).onto f h.1

/-- At a single step, preserving the one selected face permits
extension and restriction there, but forbids swapping the missing
ray with any retained one. The small system has all its unitaries. -/
theorem one_face (hk : 2 ≤ k) (i : Fin (k+1)) :
    ∃ R : Operations (Space (k+1)), R.states = (family (k+1)).states ∧
      R.effects = (family (k+1)).effects ∧ Extends (family k) R (chart i) ∧
      Restricts (family k) R (chart i) ∧ R.changes < (family (k+1)).changes := by
  obtain ⟨inc,im⟩ := chart_spec i
  refine ⟨preserving (face 1 i),rfl,rfl,?_,fun f h => inc.restrict f h.1,
    fun _ h => h.1,?_⟩
  · intro g hg
    obtain ⟨f,hf,h⟩ := inc.extend (Nat.le_succ k) g hg
    exact ⟨f,⟨hf,by rw [← im]; exact face_onto (O := family k) ((family k).onto g hg) h⟩,h⟩
  intro all
  obtain ⟨j,ne,_⟩ := BlockGeneration.third (by omega : 3 ≤ k+1) i i
  let p := Equiv.swap j i
  have a := RayPermutations.permutation p
  let Q := basisReadout (k+1)
  have hj : Q.x j ∈ face 1 i := by
    rw [face_eq]
    exact ⟨Q.state j,by rw [Q.exact_on,ite_eq_right ne.symm]⟩
  have h : ⇑(turn (p⁻¹.permMatrix ℂ)) '' face 1 i = face 1 i :=
    (all (show turn (p⁻¹.permMatrix ℂ) ∈ (family (k+1)).changes from ⟨_,a.unitary,rfl⟩)).2
  have to_i : turn (p⁻¹.permMatrix ℂ) (Q.x j) = Q.x i :=
    Subtype.ext ((a.ray j).trans (by simp [p,Q,basisReadout]))
  have bad := h.subset (show Q.x i ∈ ⇑(turn (p⁻¹.permMatrix ℂ)) '' face 1 i from ⟨_,hj,to_i⟩)
  rw [face_eq] at bad
  simpa [Q.exact_on] using (show Q.p i (Q.x i) = 0 from bad.2)

end
end Theory.ControlAscent
