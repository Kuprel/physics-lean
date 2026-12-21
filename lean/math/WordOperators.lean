import math.PacketFamily

/-!
# Unbounded operators defined on packet spans

A prescribed action on packet labels need not respect all linear
relations among the packets. A second action satisfying the matrix
adjoint identity suffices. Both graphs are then single-valued, densely
defined and closable. No independence of the labels is required.
-/
namespace Theory.WordOperators
noncomputable section
set_option autoImplicit false
open Submodule CyclicIsometry HamiltonianDictionary
open scoped InnerProductSpace ComplexConjugate

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {f g h : I → H}

def core (f : I → H) : Submodule ℂ H := span ℂ (Set.range f)

def pairs (f g : I → H) : Submodule ℂ (H × H) :=
  span ℂ (Set.range fun i => (f i,g i))

def operator (f g : I → H) : H →ₗ.[ℂ] H := (pairs f g).toLinearPMap

def tested (f g h : I → H) : Prop := ∀ i j, ⟪g i,f j⟫_ℂ = ⟪f i,h j⟫_ℂ

theorem reverse (a : tested f g h) : tested f h g := by
  intro i j
  rw [← inner_conj_symm,← inner_conj_symm (f i),a]

theorem extend (a : tested f g h) {x y : H × H} (b : x ∈ pairs f g) (c : y ∈ pairs f h) :
    ⟪x.2,y.1⟫_ℂ = ⟪x.1,y.2⟫_ℂ := by
  induction b using Submodule.span_induction with
  | mem x e =>
    obtain ⟨i,rfl⟩ := e
    induction c using Submodule.span_induction with
    | mem y e => obtain ⟨j,rfl⟩ := e; exact a i j
    | zero => simp
    | add _ _ _ _ p q => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,p,q]
    | smul _ _ _ p => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,p]
  | zero => simp
  | add _ _ _ _ p q => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,p,q]
  | smul _ _ _ p => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,p]

theorem label (f g : I → H) (i : I) : (f i,g i) ∈ pairs f g := subset_span ⟨i,rfl⟩

theorem graph (t : Total f) (a : tested f g h) : (operator f g).graph = pairs f g := by
  apply Submodule.toLinearPMap_graph_eq
  intro x b z
  apply t
  intro i
  have p := extend (reverse a) (label f h i) b
  rw [z,inner_zero_right] at p
  exact p.symm

theorem domain (f g : I → H) : (operator f g).domain = core f := by
  rw [operator,toLinearPMap_domain,pairs,Submodule.map_span,← Set.range_comp]
  rfl

theorem invariant (t : Total f) (a : tested f g h) (v : ∀ i, g i ∈ core f)
    (x : (operator f g).domain) : operator f g x ∈ core f := by
  have u := (operator f g).mem_graph x
  rw [graph t a] at u
  suffices ∀ y ∈ pairs f g, y.2 ∈ core f from this _ u
  intro y e
  induction e using Submodule.span_induction with
  | mem _ q => obtain ⟨i,rfl⟩ := q; exact v i
  | zero => exact zero_mem _
  | add _ _ _ _ p q => exact add_mem p q
  | smul c _ _ p => exact (core f).smul_mem c p

theorem adjoints (t : Total f) (a : tested f g h) :
    (operator f g).IsFormalAdjoint (operator f h) := by
  intro x y
  have p := (operator f g).mem_graph x
  have q := (operator f h).mem_graph y
  rw [graph t a] at p
  rw [graph t (reverse a)] at q
  exact extend a p q

variable [CompleteSpace H]

theorem dense (t : Total f) (g : I → H) : Dense ((operator f g).domain : Set H) := by
  rw [domain]
  have a : (core f).topologicalClosure = ⊤ := full t (core f).isClosed_topologicalClosure
    fun i => (core f).le_topologicalClosure (subset_span ⟨i,rfl⟩)
  intro x
  change x ∈ (core f).topologicalClosure
  rw [a]
  exact mem_top

theorem closable (t : Total f) (a : tested f g h) : (operator f g).IsClosable :=
  (LinearPMap.adjoint_isClosed (dense t h)).isClosable.leIsClosable
    ((adjoints t a).symm.le_adjoint (dense t h))

end
end Theory.WordOperators
