import math.GraphDictionary
import math.VacuumDictionary

/-!
# Closing fields defined by their action on vacuum words

Start with the vectors produced by finite ordered lists of field labels.
The adjoint pairing implies that prepending a label defines a closable
operator on the word span. Its closed graph gives four bounded maps which
still generate the Hilbert space from the vacuum. The resulting bounded
dictionary admits the same scalar tests as other cyclic systems.
-/

namespace Theory.FieldGraph
noncomputable section
open DoubleCommutant GraphDictionary CyclicDictionary CyclicIsometry Submodule
open RelativeGraph (vec)
open scoped InnerProductSpace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : List I → H} {j : I → I}

structure Core (v : List I → H) (j : I → I) : Prop where
  cyclic : Total v
  adjoint : ∀ i l r, ⟪v (i :: l),v r⟫_ℂ = ⟪v l,v (j i :: r)⟫_ℂ

def inputs (v : List I → H) (i : I) :=
  span ℂ (Set.range fun w => vec (v w) (v (i :: w)))

def graph (v : List I → H) (i : I) := (inputs v i).topologicalClosure

theorem generator (v : List I → H) (i : I) (w : List I) :
    vec (v w) (v (i :: w)) ∈ graph v i :=
  (inputs v i).le_topologicalClosure (subset_span ⟨w,rfl⟩)

theorem Core.test (h : Core v j) (i : I) (w : List I) {z : Pair H}
    (hz : z ∈ graph v i) : ⟪z.ofLp.2,v w⟫_ℂ = ⟪z.ofLp.1,v (j i :: w)⟫_ℂ := by
  have c : IsClosed {p : Pair H | ⟪p.ofLp.2,v w⟫_ℂ = ⟪p.ofLp.1,v (j i :: w)⟫_ℂ} :=
    isClosed_eq ((continuous_snd.comp flat.continuous).inner continuous_const)
      ((continuous_fst.comp flat.continuous).inner continuous_const)
  apply closure_minimal (s := (inputs v i : Set (Pair H))) _ c hz
  intro p hp
  change p ∈ inputs v i at hp
  change ⟪p.ofLp.2,v w⟫_ℂ = ⟪p.ofLp.1,v (j i :: w)⟫_ℂ
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨l,rfl⟩ := hp; exact h.adjoint i l w
  | zero => simp
  | add x y _ _ ex ey => simp only [WithLp.ofLp_add,Prod.snd_add,Prod.fst_add,
      inner_add_left,ex,ey]
  | smul a x _ ex =>
    change ⟪a • x.ofLp.2,v w⟫_ℂ = ⟪a • x.ofLp.1,v (j i :: w)⟫_ℂ
    rw [inner_smul_left,inner_smul_left,ex]

theorem Core.single (h : Core v j) (i : I) : SingleValued (graph v i) := by
  intro y hy
  apply h.cyclic
  intro w
  rw [← inner_conj_symm]
  have e : ⟪y,v w⟫_ℂ = ⟪(0:H),v (j i :: w)⟫_ℂ := h.test i w hy
  rw [e,inner_zero_left,map_zero]

def relation (v : List I → H) (i : I) : Submodule ℂ (H × H) :=
  (graph v i).comap flat.symm.toLinearEquiv.toLinearMap

def field (v : List I → H) (i : I) : H →ₗ.[ℂ] H := (relation v i).toLinearPMap

theorem Core.relation_eq (h : Core v j) (i : I) : (field v i).graph = relation v i := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ e hx
  change x = 0 at hx
  subst x
  exact h.single i _ e

theorem Core.field_graph (h : Core v j) (i : I) (x y : H) :
    (x,y) ∈ (field v i).graph ↔ vec x y ∈ graph v i := by
  rw [h.relation_eq]
  rfl

theorem Core.closed (h : Core v j) (i : I) :
    IsClosed ((field v i).graph : Set (H × H)) := by
  rw [h.relation_eq]
  exact (inputs v i).isClosed_topologicalClosure.preimage flat.symm.continuous

variable [CompleteSpace H]

theorem Core.dense (h : Core v j) (i : I) : Dense ((field v i).domain : Set H) := by
  have e := full h.cyclic (field v i).domain.isClosed_topologicalClosure (by
    intro w
    apply (field v i).domain.le_topologicalClosure
    obtain ⟨x,hx,_⟩ := ((field v i).mem_graph_iff).mp
      ((h.field_graph i _ _).mpr (generator v i w))
    change x.val = v w at hx
    exact hx ▸ x.property)
  intro x
  exact (show x ∈ (field v i).domain.topologicalClosure from e.symm ▸ mem_top)

instance projected (v : List I → H) (i : I) : (graph v i).HasOrthogonalProjection := by
  let : CompleteSpace (graph v i) := (inputs v i).isClosed_topologicalClosure.completeSpace_coe
  exact HasOrthogonalProjection.ofCompleteSpace _

abbrev Probe (I : Type*) := I × Bool × Bool

def swap (u : Probe I) : Probe I := (u.1,u.2.2,u.2.1)

def probe (v : List I → H) (u : Probe I) (x : H) :=
  block (graph v u.1) u.2.1 u.2.2 x

theorem bounded (v : List I → H) (u : Probe I) (x : H) : ‖probe v u x‖ ≤ ‖x‖ :=
  contraction _ _ _ _

theorem adjoints (v : List I → H) : Paired (probe v) swap :=
  fun _ => GraphDictionary.paired _ _ _

theorem Core.probe_total (h : Core v j) : Total (word (probe v) (v [])) := by
  let p := word (probe v) (v [])
  let S := span ℂ (Set.range p)
  let M := S.topologicalClosure
  let : CompleteSpace M := S.isClosed_topologicalClosure.completeSpace_coe
  let : M.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace M
  have step (i : I) (b c : Bool) : ∀ x ∈ M, block (graph v i) b c x ∈ M := by
    let A := block (graph v i) b c
    suffices (M : Set _) ⊆ A ⁻¹' (M : Set _) from fun _ hx => this hx
    apply closure_minimal (s := (S : Set H)) _ (S.isClosed_topologicalClosure.preimage A.continuous)
    change S ≤ M.comap A.toLinearMap
    apply span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact S.le_topologicalClosure (subset_span ⟨(i,b,c) :: w,rfl⟩)
  have cover : M = ⊤ := by
    apply full h.cyclic S.isClosed_topologicalClosure
    intro w
    induction w with
    | nil => exact S.le_topologicalClosure (subset_span ⟨[],rfl⟩)
    | cons i w ih => exact invariant _ (h.single i) M (step i) ih (generator v i w)
  intro x hx
  have e : x ∈ Mᗮ := by
    apply (M.mem_orthogonal x).mpr
    suffices (M : Set _) ⊆ {y | ⟪y,x⟫_ℂ = 0} from fun _ hy => this hy
    apply closure_minimal (s := (S : Set H)) _ (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const)
    intro y hy
    change y ∈ S at hy
    change ⟪y,x⟫_ℂ = 0
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨w,rfl⟩ := hy; exact hx w
    | zero => simp
    | add x y _ _ h k => simp [inner_add_left, h,k]
    | smul a x _ h => simp [inner_smul_left, h]
  exact inner_self_eq_zero.mp ((M.mem_orthogonal x).mp e x (cover.symm ▸ mem_top))


/-- Inserting time translations leaves the bounded system cyclic. -/
theorem Core.regular (h : Core v j) {U : ℝ → H → H}
    (a : Paired U Neg.neg) (c : ∀ x, Continuous (fun t => U t x)) :
    Regular (v []) U (probe v) swap where
  total := by
    intro x hx
    apply h.probe_total
    intro w
    have e : word (probe v) (v []) w =
        word (act U (probe v)) (v []) (w.map Sum.inr) := by
      induction w with
      | nil => rfl
      | cons i w ih => rw [word,ih,List.map_cons,word]; rfl
    rw [e]
    exact hx _
  time := a
  observable := adjoints v
  continuous := c

end
end Theory.FieldGraph
