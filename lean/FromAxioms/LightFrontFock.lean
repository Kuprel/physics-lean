import FromAxioms.LightFrontEntire

/-!
# One state space for all null cuts

Complex totality of the real data and analytic continuation on affine
lines imply cyclicity of the full coherent representation. No unused
Fock directions are lost by restricting the generating family to a cut.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open ScalarCoherent ScalarPlane Submodule
open scoped ClosedSubmodule

theorem ofReal_smul_one (r : ℝ) (x : One) : (r:ℂ) • x = r • x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (r:ℂ) x,Lp.coeFn_smul r x] with p a b
  rw [a,b,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]

namespace Cut
variable (C : Cut)

theorem zero : (0:One) ∈ C.space := by
  rw [space,mem_preimage,map_zero]
  exact base.zero_mem

theorem add {x y : One} (a : x ∈ C.space) (b : y ∈ C.space) : x+y ∈ C.space := by
  rw [space,mem_preimage,map_add]
  exact base.add_mem a b

theorem smul (r : ℝ) {x : One} (a : x ∈ C.space) : r • x ∈ C.space := by
  rw [space,mem_preimage,← ofReal_smul_one,map_smul,ofReal_smul_one]
  exact base.smul_mem r a

def complexSpan : Submodule ℂ One where
  carrier := {z | ∃ x ∈ C.space, ∃ y ∈ C.space, z = x + I • y}
  zero_mem' := ⟨0,C.zero,0,C.zero,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨u,hu,v,hv,rfl⟩
    exact ⟨x+u,C.add hx hu,y+v,C.add hy hv,by rw [smul_add];abel⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨c.re • x + (-c.im) • y,C.add (C.smul _ hx) (C.smul _ hy),
      c.im • x + c.re • y,C.add (C.smul _ hx) (C.smul _ hy),?_⟩
    simp only [← ofReal_smul_one,ofReal_neg]
    have b : c * I = -(c.im:ℂ) + I * c.re := by
      apply Complex.ext <;> simp
    rw [smul_add,smul_smul,b]
    conv_lhs => lhs; rw [← re_add_im c]
    module

theorem dense : C.complexSpan.topologicalClosure = ⊤ := by
  refine CyclicIsometry.full (C.total 0) C.complexSpan.isClosed_topologicalClosure
    (fun f => C.complexSpan.le_topologicalClosure ?_)
  exact ⟨_,(C.mem _).mpr (ψ_mem 0 f),0,C.zero,by simp⟩

def subspace := ScalarCoherent.space (fun w : C.space => normalized w.val)

theorem subspace_le : C.subspace ≤ symmetricSpace := by
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _))
  rintro _ ⟨w,rfl⟩
  exact normal_mem _

theorem coefficient_zero {v : Bosons} (h : v ∈ symmetricSpace) (a : v ∈ C.subspaceᗮ)
    (z : One) : ⟪v,normalized z⟫_ℂ = 0 := by
  have k (x : One) (hx : x ∈ C.space) : ⟪v,normalized x⟫_ℂ = 0 := by
    rw [← inner_conj_symm,(C.subspace.mem_orthogonal _).mp a _ (show
      normalized x ∈ C.subspace from
      (embed (fun w : C.space => normalized w.val) ⟨x,hx⟩).property),map_zero]
  have e : closure (C.complexSpan : Set One) ⊆ {x | ⟪v,normalized x⟫_ℂ = 0} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_normalized)
      continuous_const)
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact complex_line h x y (fun r => k _ (C.add hx (C.smul r hy))) I
  exact e (show z ∈ C.complexSpan.topologicalClosure by rw [C.dense];exact mem_top)

theorem fock_mem (z : One) : normalized z ∈ C.subspace := by
  let S := C.subspace
  let : CompleteSpace S := inferInstanceAs (CompleteSpace (ScalarPlane.States C.space))
  let : S.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace S
  let u := S.starProjection (normalized z)
  have hu : u ∈ S := S.starProjection_apply_mem _
  have oth : normalized z - u ∈ Sᗮ := sub_starProjection_mem_orthogonal _
  have eq := C.coefficient_zero (symmetricSpace.sub_mem (normal_mem z) (C.subspace_le hu)) oth z
  have d : ⟪normalized z-u,u⟫_ℂ = 0 := by
    rw [← inner_conj_symm,(S.mem_orthogonal _).mp oth _ hu,map_zero]
  have j : normalized z = u := sub_eq_zero.mp
    ((inner_self_eq_zero (𝕜:=ℂ)).mp (by rw [inner_sub_right,eq,d,sub_zero]))
  exact j.symm ▸ hu

theorem fock_eq : C.subspace = symmetricSpace := by
  refine le_antisymm C.subspace_le (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr ?_) (Submodule.isClosed_topologicalClosure _))
  rintro _ ⟨z,rfl⟩
  exact C.fock_mem z

def coherent (z : One) : ScalarPlane.States C.space := ⟨normalized z,C.fock_mem z⟩

theorem coherent_val (z : One) : (C.coherent z).val = normalized z := rfl

theorem coherent_inner (x y : One) :
    ⟪C.coherent x,C.coherent y⟫_ℂ =
      exp (-(⟪x,x⟫_ℂ + ⟪y,y⟫_ℂ)/2 + ⟪x,y⟫_ℂ) := gaussian x y

theorem coherent_norm (x : One) : ‖C.coherent x‖ = 1 := normal_one x

theorem coherent_cont : Continuous C.coherent :=
  continuous_normalized.subtype_mk C.fock_mem

theorem coherent_total : CyclicIsometry.Total C.coherent := by
  intro x hx
  exact ScalarCoherent.total (fun z : C.space => normalized z.val) x fun z => hx z.val

end Cut

end
end FromAxioms.LightFront
