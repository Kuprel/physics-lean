import math.GalerkinStationary

/-!
# The closure of the autonomous test Hamiltonian

Conservation and uniqueness of weak evolution identify a graph core
for the full Stone generator. Neither a choice of self-adjoint extension
nor a separate symmetry hypothesis appears in the construction.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Complex Submodule Stone GraphDeficiency
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : D → H}

def testGraph (B : D → H) : Submodule ℂ (H × H) :=
  span ℂ (Set.range fun y : D => (y.val,-I • B y))

def testHamiltonian (B : D → H) := (testGraph B).toLinearPMap

theorem marked (B : D → H) (y : D) : (y.val,-I • B y) ∈ testGraph B :=
  subset_span ⟨y,rfl⟩

theorem domain (B : D → H) : (testHamiltonian B).domain = D := by
  rw [testHamiltonian,toLinearPMap_domain,testGraph,Submodule.map_span,← Set.range_comp]
  change span ℂ (Set.range fun y : D => y.val) = D
  rw [show Set.range (fun y : D => y.val) = (D : Set H) from
    Set.ext fun x => ⟨by rintro ⟨v,rfl⟩; exact v.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩,span_eq]

variable [CompleteSpace H] (p : CompleteLaw (fun _ => B))

theorem CompleteLaw.le_generator : testGraph B ≤ (generator p.group).graph := by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact p.member y

theorem CompleteLaw.le_adjoint : (generator p.group).graph ≤ (testGraph B).adjoint := by
  intro u e
  have h := LinearPMap.adjoint_graph_eq_graph_adjoint (Stone.dense p.group)
  rw [LinearPMap.isSelfAdjoint_def.mp (self_adjoint p.group)] at h
  rw [mem_adjoint_iff]
  exact fun a b q => (mem_adjoint_iff _ _).mp (h.le e) a b (p.le_generator q)

theorem CompleteLaw.core : (testGraph B).topologicalClosure = (generator p.group).graph :=
  le_antisymm
    (Submodule.topologicalClosure_minimal _ p.le_generator (self_adjoint p.group).isClosed)
    (p.le_adjoint.trans (resolved (p.le_generator.trans p.le_adjoint)
      (p.no_defect (marked B))))

include p in
theorem CompleteLaw.operator_graph :
    (testHamiltonian B).graph = testGraph B := by
  apply Submodule.toLinearPMap_graph_eq
  intro z h e
  have a := p.le_generator h
  obtain ⟨u,r,v⟩ := (generator p.group).mem_graph_iff.mp a
  have m : u = 0 := Subtype.ext (r.trans e)
  change generator p.group u = z.2 at v
  rw [← v,m]
  exact map_zero (generator p.group).toFun

theorem CompleteLaw.hamiltonian :
    (testHamiltonian B).closure = generator p.group := by
  have k : (testHamiltonian B).IsClosable := by
    refine ⟨generator p.group,?_⟩
    rw [p.operator_graph,p.core]
  apply LinearPMap.eq_of_eq_graph
  rw [← k.graph_closure_eq_closure_graph,p.operator_graph,p.core]

end
end Theory.Galerkin
