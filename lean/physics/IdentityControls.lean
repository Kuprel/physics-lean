import math.IdentityControls
import physics.TestExtension
import physics.BitTestLimits

open Theory.OperationalProperties

namespace Theory.IdentityControls
noncomputable section
open Set Matrix ModelOperations QuantumTheory ManyTables Axioms
open StateAutomorphisms KadisonWigner QuantumOperations QuantumCone
open scoped ComplexOrder Kronecker

variable {F : ℕ → StateCount.System} (O : Family F)

theorem sequential (n : ℕ) :
    ModelOperations.Sequential ((restrict O n).changes : Set (Module.End ℝ (F n).Space)) ∧ A2 (restrict O n) := by
  refine ⟨fun _ hf _ hg => (restrict O n).changes.mul_mem hf hg,?_⟩
  intro g hg e he
  obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
  exact he

/-- The identity label makes the former condition hold by a constant path. -/
theorem sectors {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V) :
    ClosedControls (1 : Unit →* (V →L[ℝ] V)) ∧ Sectorwise (1 : Unit →* (V →L[ℝ] V)) S id :=
  ⟨(Set.finite_range _).isClosed,fun _ _ _ _ h => ⟨_,Joined.refl _,h⟩⟩

theorem idle (T : Tables F) : IdleExtensions T (restrict O) := by
  constructor
  · intro n g hg
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    refine ⟨1,(restrict O _).changes.one_mem,fun z => ?_⟩
    change _ = TensorProduct.map LinearMap.id LinearMap.id _
    rw [TensorProduct.map_id]
    rfl
  · intro g hg
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    refine ⟨1,(restrict O _).changes.one_mem,fun z => ?_⟩
    change _ = TensorProduct.map LinearMap.id LinearMap.id _
    rw [TensorProduct.map_id]
    rfl

/-- Pair access still has a device to route, even at the smallest width. -/
theorem access (T : Tables F) (b : Sites F) (J : PairWigner.Chart) :
    A16 T (restrict O) b ⊥ J := by
  intro n _ j hj R hr
  obtain rfl : R = 1 := Subgroup.mem_bot.mp hr
  refine ⟨1,(restrict O _).changes.one_mem,?_⟩
  intro a ha B hB eq x hx
  have h := PairGates.point_inj (J := J) (PairGroup.product_mem (ha 0) (ha j)) hB eq
  exact hx.trans ((LocalExperiments.split_product hj a).trans (congrArg _ h))

/-- OmissionFace and A19 use the same embeddings. Both A20 and A21 are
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

theorem mixture (n : ℕ) : A1 (lab n) := by
  intro x hx y hy a b ha hb hab
  exact convex_densities (ι := Fin n) (x := x.val) (y := y.val) hx hy ha hb hab

theorem record {n : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin n) :
    A3 (lab n) (QuantumOperations.chart e) := by
  intro p hp
  exact processing e 1 (family n).changes.one_mem p (by
    intro i
    rcases hp i with h|h <;> simp [h])

theorem bit_tests : BitCompleteness (lab 2) :=
  BitTestLimits.of_all_effects _ (fun _ h => h)

theorem faces : TestExtension.Subspaces lab := by
  apply omissions
  intro k hk x p hx hp read total
  obtain ⟨j,h⟩ := PerfectReadout.all_measurements k hk x p hx hp read total
  exact ⟨j,⟨h.faithful,h.face⟩,h.restrictTest,h.extend,h.restrict⟩

/-- No labelling can make identity controls satisfy PureTransport when there are
two distinct pure preparations. -/
theorem no_motion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (ne : x ≠ y) : ¬ PureTransport (1 : Unit →* (V →L[ℝ] V)) S := by
  intro h
  obtain ⟨⟨_,_,rfl⟩,_,eq⟩ := h x hx y hy
  exact ne eq

open scoped Matrix.Norms.Elementwise in
/-- The two computational basis preparations witness the obstruction
in the actual density coordinates of the bit. -/
theorem excluded :
    let M := Matrix (Fin 2) (Fin 2) ℂ
    ¬ PureTransport (1 : Unit →* (M →L[ℝ] M)) (densities (Fin 2)) := by
  have pure (i : Fin 2) : basisP i ∈ (densities (Fin 2)).extremePoints ℝ := by
    rw [extremePoints_densities]
    exact ⟨Pi.single i 1,by simp,rfl⟩
  apply no_motion (pure 0) (pure 1) _
  intro eq
  have h := congrArg (fun X => X 0 0) eq
  norm_num [basisP_eq,Matrix.single_apply] at h
end
end Theory.IdentityControls
