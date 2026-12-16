import FromAxioms.TestExtension
import FromAxioms.BitTestLimits

/-!
# What the source predicates allow when all controls are identities

Changing the available transformations leaves every preparation, effect
and joint experiment unchanged. Fix each pure state's own coordinate as
its sector. The former sectorwise rule, idle extension, pair access
and both directions of the omission law still hold. A11 rules out
this family even if one chooses a different label for every state.
-/
namespace FromAxioms.IdentityControls
noncomputable section
open Set Matrix ModelOperations QuantumTheory ManyTables SourceNode
open StateAutomorphisms KadisonWigner QuantumOperations QuantumCone
open scoped ComplexOrder Kronecker

variable {F : ℕ → StateCount.System} (O : Family F)

/-- Keep exactly the same states and tests at every level. -/
def restrict : Family F := fun n => {
  states := (O n).states
  effects := (O n).effects
  valid := (O n).valid
  changes := ⊥
  onto := by
    intro g hg
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    exact image_id _ }

theorem sequential (n : ℕ) :
    A2 ((restrict O n).changes : Set (Module.End ℝ (F n).Space)) ∧ A3 (restrict O n) := by
  refine ⟨fun _ hf _ hg => (restrict O n).changes.mul_mem hf hg,?_⟩
  intro g hg e he
  obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
  exact he

/-- The identity label makes the former condition hold by a constant path. -/
theorem sectors {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V) :
    A10 (1 : Unit →* (V →L[ℝ] V)) ∧ Sectorwise (1 : Unit →* (V →L[ℝ] V)) S id :=
  ⟨(Set.finite_range _).isClosed,fun _ _ _ _ h => ⟨_,Joined.refl _,h⟩⟩

theorem idle (T : Tables F) : A13 T (restrict O) := by
  intro n _ g hg
  obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
  refine ⟨1,(restrict O _).changes.one_mem,fun z => ?_⟩
  change _ = TensorProduct.map LinearMap.id LinearMap.id _
  rw [TensorProduct.map_id]
  rfl

/-- Pair access still has a device to route, even at the smallest width. -/
theorem access (T : Tables F) (b : Sites F) (J : PairWigner.Chart) :
    A14 T (restrict O) b ⊥ J := by
  intro n _ j hj R hr
  obtain rfl : R = 1 := Subgroup.mem_bot.mp hr
  refine ⟨1,(restrict O _).changes.one_mem,?_⟩
  intro a ha B hB eq x hx
  have h := PairGates.point_inj (J := J) (PairGroup.product_mem (ha 0) (ha j)) hB eq
  exact hx.trans ((LocalExperiments.split_product hj a).trans (congrArg _ h))

/-- A15 and A16 use the same embeddings. Both A17 and A18 are
witnessed by identity transformations on those very embeddings. -/
theorem omissions (sub : TestExtension.Subspaces O) :
    TestExtension.Subspaces (restrict O) := by
  intro k hk x p hx hp read total
  obtain ⟨j,face,tests,_,_⟩ := sub k hk x p hx hp read total
  refine ⟨j,face,tests,?_,?_⟩
  · intro g hg
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    exact ⟨1,(restrict O _).changes.one_mem,fun _ _ => rfl⟩
  · intro g hg _
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    exact ⟨1,(restrict O _).changes.one_mem,fun _ _ => rfl⟩

/-- Any successful reconstruction would implement a nonidentity bit flip.
Surjectivity on density matrices prevents choosing a chart to hide it. -/
theorem bit_motion (h : Reconstructed O 2) :
    ∃ g ∈ (O 2).changes, ∃ x ∈ (O 2).states, g x ≠ x := by
  obtain ⟨C,hc⟩ := h
  have unit : Qubit.σxᴴ * Qubit.σx = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Qubit.σx,Matrix.one_apply]
  have density : basisP (0 : Fin 2) ∈ densities (Fin 2) := ketbra_mem (by simp)
  obtain ⟨x,hx,eq⟩ := hc.states.surjOn density
  obtain ⟨g,hg,flip⟩ := hc.gate _ unit
  refine ⟨g,hg,x,hx,fun fixed => ?_⟩
  have h := flip x hx
  rw [fixed,eq] at h
  have bad := congrArg (fun A => A 0 0) h
  simp only [conjN_apply,basisP_eq,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.conjTranspose_apply] at bad
  norm_num [Matrix.single_apply,Qubit.σx] at bad

theorem failure : ¬ Reconstructed (restrict O) 2 := by
  intro h
  obtain ⟨g,hg,x,_,ne⟩ := bit_motion _ h
  obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
  exact ne rfl

/-- In this concrete family every density matrix and every bounded
linear probability rule is available. -/
abbrev lab := restrict family

theorem mixture (n : ℕ) : A1 (lab n) := by
  intro x hx y hy a b ha hb hab
  exact convex_densities (ι := Fin n) (x := x.val) (y := y.val) hx hy ha hb hab

theorem record {n : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin n) :
    A6 (lab n) (QuantumOperations.chart e) := by
  intro p hp
  exact processing e 1 (family n).changes.one_mem p (by
    intro i
    rcases hp i with h|h <;> simp [h])

theorem bit_tests : A12 (lab 2) :=
  BitTestLimits.a12_of_complete _ (fun _ h => h)

theorem faces : TestExtension.Subspaces lab := by
  apply omissions
  intro k hk x p hx hp read total
  obtain ⟨j,h⟩ := PerfectReadout.all_measurements k hk x p hx hp read total
  exact ⟨j,⟨h.faithful,h.face⟩,h.restrictTest,h.extend,h.restrict⟩

/-- No labelling can make identity controls satisfy A11 when there are
two distinct pure preparations. -/
theorem no_motion {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (ne : x ≠ y) (label : V → I) : ¬ A11 (1 : Unit →* (V →L[ℝ] V)) S label := by
  intro h
  obtain ⟨⟨_,_,rfl⟩,_,eq⟩ := h.reach x hx y hy
  exact ne eq

open scoped Matrix.Norms.Elementwise in
/-- The two computational basis preparations witness the obstruction
in the actual density coordinates of the bit. -/
theorem excluded {I : Type*} (label : Matrix (Fin 2) (Fin 2) ℂ → I) :
    let M := Matrix (Fin 2) (Fin 2) ℂ
    ¬ A11 (1 : Unit →* (M →L[ℝ] M)) (densities (Fin 2)) label := by
  have pure (i : Fin 2) : basisP i ∈ (densities (Fin 2)).extremePoints ℝ := by
    rw [extremePoints_densities]
    exact ⟨Pi.single i 1,by simp,rfl⟩
  apply no_motion (pure 0) (pure 1) _ label
  intro eq
  have h := congrArg (fun X => X 0 0) eq
  norm_num [basisP_eq,Matrix.single_apply] at h

end
end FromAxioms.IdentityControls
