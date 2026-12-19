import math.FixedObservables
import math.MatrixSymmetries

/-!
# Orientation of a path of control devices

The two possible actions on Hermitian matrices form disjoint closed
sets. A path starting at the identity stays in the unitary component.
We work on the matrix span, so no constraints on an operator outside
the span and no closedness of the laboratory group are required.
-/
namespace Theory.ControlOrientation
noncomputable section
open Set Matrix QuantumOperations QuantumCone ModelOperations MatrixControlPaths
open FixedObservables KadisonWigner UnitaryActions MatrixBasis StateAutomorphisms
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => M →L[ℝ] M

def side (n : ℕ) (s : Bool) : Set (Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) :=
  {f | ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ ∀ x : Space n, f x.val = conjN U (orient s x.val)}

theorem closed (hn : 1 ≤ n) (s : Bool) : IsClosed (side n s) := by
  let read (f : E) (x : Space n) := f x.val
  let act (g : E) (x : Space n) := g (orient s x.val)
  have a : Continuous read := continuous_pi fun _ => continuous_id.clm_apply continuous_const
  have b : Continuous act := continuous_pi fun _ => continuous_id.clm_apply continuous_const
  have eq : side n s = read ⁻¹' (act '' range (controls n)) := by
    ext f
    constructor
    · rintro ⟨U,hu,e⟩
      let u : unitary M := ⟨U,hu,mul_eq_one_comm.mp hu⟩
      exact ⟨controls n u,mem_range_self _,funext fun x => (e x).symm⟩
    · rintro ⟨_,⟨u,rfl⟩,e⟩
      exact ⟨u.val,mem_unitaryGroup_iff'.mp u.property,fun x => congrFun e.symm x⟩
  rw [eq]
  exact ((compact_image n hn).image b).isClosed.preimage a

theorem separate [Nontrivial (Fin n)] : Disjoint (side n false) (side n true) := by
  apply Set.disjoint_left.mpr
  rintro f ⟨U,hu,e⟩ ⟨V,hv,r⟩
  apply conj_ne_conj_transpose hu hv
  intro A ha
  let x : Space n := ⟨A,hermitian_mem_span ha⟩
  exact (e x).symm.trans (r x)

variable {H : Type*} [Group H] {O : Operations (Space n)} {ρ : H →* (Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ)}

theorem cases_of (states : O.states = (family n).states) (actual : Realizes O ρ) :
    range ρ ⊆ side n false ∪ side n true := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨g,hg,e⟩ := actual.2 u
  rcases MatrixSymmetries.forms (MatrixSymmetries.maximal states hg) with
      ⟨U,hu,rfl⟩|⟨U,hu,rfl⟩
  · exact Or.inl ⟨U,hu,fun x => (e x).symm⟩
  · exact Or.inr ⟨U,hu,fun x => (e x).symm⟩

theorem joined [Nontrivial (Fin n)] (states : O.states = (family n).states)
    (actual : Realizes O ρ) {f : range ρ}
    (path : Joined (⟨1,1,map_one ρ⟩ : range ρ) f) : f.val ∈ side n false := by
  obtain ⟨p⟩ := path
  let a (t : unitInterval) := (p t).val
  have c : Continuous a := continuous_subtype_val.comp p.continuous
  have sub : range a ⊆ side n false ∪ side n true := by
    rintro _ ⟨t,rfl⟩
    exact cases_of states actual (p t).property
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (Fin.nontrivial_iff_two_le.mp ‹_›)
  have h := isPreconnected_closed_iff.mp (isPreconnected_range c) _ _
    (closed hn false) (closed hn true) sub
  have h0 : (1 : E) ∈ range a := ⟨0,congrArg Subtype.val p.source⟩
  have h1 : f.val ∈ range a := ⟨1,congrArg Subtype.val p.target⟩
  have start : (1 : E) ∈ side n false :=
    ⟨1,by simp,fun x => (conjN_one x.val).symm⟩
  rcases sub h1 with hf|hf
  · exact hf
  obtain ⟨_,_,l,r⟩ := h ⟨_,h0,start⟩ ⟨_,h1,hf⟩
  exact False.elim (Set.disjoint_left.mp separate l r)

/-- The unitary part of the available controls acts transitively,
with both directions realized in the laboratory. -/
def Motion (O : Operations (Space n)) : Prop :=
  ∀ P ∈ (densities (Fin n)).extremePoints ℝ, ∀ Q ∈ (densities (Fin n)).extremePoints ℝ,
    ∃ U : M, Uᴴ * U = 1 ∧ turn U ∈ O.changes ∧ turn Uᴴ ∈ O.changes ∧ conjN U P = Q

theorem inverse (actual : Realizes O ρ) {u : H} {U : M} (hu : Uᴴ * U = 1)
    (e : ∀ x : Space n, ρ u x.val = conjN U x.val) : turn Uᴴ ∈ O.changes := by
  obtain ⟨g,hg,act⟩ := actual.2 u⁻¹
  have eq : g = turn Uᴴ := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [act]
    have h := e (turn Uᴴ x)
    change ρ u (conjN Uᴴ x.val) = conjN U (conjN Uᴴ x.val) at h
    rw [← conjN_mul,mul_eq_one_comm.mp hu,conjN_one] at h
    calc
      _ = ρ u⁻¹ (ρ u (conjN Uᴴ x.val)) := by rw [h]
      _ = _ := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl
  exact eq ▸ hg

theorem motion [Nontrivial (Fin n)] (states : O.states = (family n).states)
    (actual : Realizes O ρ)
    (move : ∀ P ∈ (densities (Fin n)).extremePoints ℝ,
      ∀ Q ∈ (densities (Fin n)).extremePoints ℝ,
        ∃ f : range ρ, Joined (⟨1,1,map_one ρ⟩ : range ρ) f ∧ f.val P = Q) : Motion O := by
  intro P hp Q hq
  obtain ⟨⟨_,u,rfl⟩,path,eq⟩ := move P hp Q hq
  obtain ⟨U,hu,h⟩ := joined states actual path
  have e : ∀ x : Space n, ρ u x.val = conjN U x.val := h
  have avail : turn U ∈ O.changes := by
    obtain ⟨g,hg,a⟩ := actual.2 u
    have same : g = turn U := LinearMap.ext fun x => Subtype.ext ((a x).trans (e x))
    exact same ▸ hg
  let x : Space n := ⟨P,hermitian_mem_span hp.1.1.isHermitian⟩
  exact ⟨U,hu,avail,inverse actual hu e,(e x).symm.trans eq⟩

theorem pure_ray {U : M} (hu : Uᴴ * U = 1) (i : Fin n) :
    conjN U (basisP i) ∈ (densities (Fin n)).extremePoints ℝ := by
  rw [extremePoints_densities,basisP,conjN_ketbra]
  refine ⟨_,?_,rfl⟩
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec]
  simp

theorem basis_ray (i : Fin n) : basisP i ∈ (densities (Fin n)).extremePoints ℝ := by
  simpa only [conjN_one] using pure_ray (U := 1) (by simp) i

end
end Theory.ControlOrientation
