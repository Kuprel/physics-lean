import math.ShiftGraph
import math.SqueezeLadder

/-!
# The two unbounded occupation operators

The input domain of creation is the weighted square-summability
domain. The reverse shift has a different domain because it ignores
labels without a predecessor. The adjoint pairing follows by
reindexing the sequence-space inner product.
-/
namespace Theory.OccupationShift.Shift
noncomputable section
set_option autoImplicit false
open DiagonalEnergy DoubleCommutant BosonLevels Squeezing
open scoped InnerProductSpace
variable {ι : Type*} [DecidableEq ι] (S : Shift ι)

def relation (b : Bool) : Submodule ℂ (Space ι × Space ι) :=
  (S.graph b).comap flat.symm.toLinearEquiv.toLinearMap

def operator (b : Bool) : Space ι →ₗ.[ℂ] Space ι := (S.relation b).toLinearPMap

theorem graph_operator (b : Bool) : (S.operator b).graph = S.relation b := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ e hx
  change S.Acts b x y at e
  change x = 0 at hx
  subst x
  change y = 0
  apply lp.ext
  funext i
  rw [e,inner_zero_right]
  rfl

theorem graph_pair (b : Bool) (x y : Space ι) :
    (x,y) ∈ (S.operator b).graph ↔ S.Acts b x y := by rw [graph_operator]; rfl

theorem domain_iff (b : Bool) (x : Space ι) :
    x ∈ (S.operator b).domain ↔ Summable (fun i => ‖⟪S.out (!b) i,x⟫_ℂ‖^2) := by
  rw [← domain]
  constructor
  · intro hx
    exact ⟨_,(S.graph_pair b x _).mp ((S.operator b).mem_graph ⟨x,hx⟩)⟩
  · rintro ⟨y,h⟩
    exact LinearPMap.mem_domain_of_mem_graph ((S.graph_pair _ _ _).mpr h)

theorem domain_up (x : Space ι) :
    x ∈ (S.operator true).domain ↔ Summable (fun i => ‖(S.rate i : ℂ) * x i‖^2) := by
  rw [domain_iff,Bool.not_true,← S.inj.summable_iff (fun i hi => by
    rw [S.ground hi,inner_zero_left,norm_zero,zero_pow (by decide)])]
  simp only [Function.comp_def,S.lower,inner_smul_left,Complex.conj_ofReal,read_basis]

theorem domain_down (x : Space ι) :
    x ∈ (S.operator false).domain ↔ Summable (fun i => ‖(S.rate i : ℂ) * x (S.push i)‖^2) := by
  rw [domain_iff]
  simp only [Bool.not_false,S.raise,inner_smul_left,Complex.conj_ofReal,read_basis]

theorem operator_closed (b : Bool) :
    IsClosed ((S.operator b).graph : Set (Space ι × Space ι)) := by
  rw [graph_operator]
  exact (S.closed b).preimage flat.symm.continuous

theorem adjoints : Adjoints (S.operator true).graph (S.operator false).graph := by
  refine ⟨S.operator_closed _,S.operator_closed _,?_⟩
  intro x a y b hx hy
  rw [S.graph_pair] at hx hy
  have hz (i : ι) (hi : i ∉ Set.range S.push) : ⟪a i,y i⟫_ℂ = 0 := by
    rw [hx.missing i hi,inner_zero_left]
  have u := (S.inj.hasSum_iff hz).mpr (lp.hasSum_inner a y)
  apply u.unique
  refine (lp.hasSum_inner x b).congr_fun fun i => ?_
  simp only [Function.comp_apply,hx.up,hy.down,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

end
end Theory.OccupationShift.Shift
