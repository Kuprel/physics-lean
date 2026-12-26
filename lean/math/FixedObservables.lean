import math.MatrixControlPaths
import math.RegisterControls

/-!
# Fixed observables and pure-state motion

A family of unitary conjugations transitive on rank-one projections cannot
fix a nonscalar Hermitian observable. Only motion between the spectral
projections of that one observable is needed. For a pointwise stabilizer
this gives an exact criterion for transitivity.
-/
namespace Theory.FixedObservables
noncomputable section
open Matrix Set Universal StateAutomorphisms KadisonWigner UnitaryActions
open QuantumCone QuantumOperations MatrixControlPaths RegisterControls ModelOperations
open scoped ComplexOrder Matrix.Norms.L2Operator

section Invariance
variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "A" => Matrix α α ℂ

/-- All eigenvalues agree if each spectral line can be taken to every
other by a unitary fixing the observable. No group or topology is needed. -/
theorem scalar_of_motion {X : A} (hx : X.IsHermitian)
    (move : ∀ P ∈ (densities α).extremePoints ℝ, ∀ Q ∈ (densities α).extremePoints ℝ,
      ∃ U : A, Uᴴ * U = 1 ∧ conjN U X = X ∧ conjN U P = Q) :
    ∃ c : ℝ, X = c • (1 : A) := by
  cases isEmpty_or_nonempty α with
  | inl h => exact ⟨0,Matrix.ext fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨v,p,hv,e⟩ := spectral hx
    let P (j) := ketbra (v j) (v j)
    have pure (j) : P j ∈ (densities α).extremePoints ℝ := by
      rw [extremePoints_densities]
      exact ⟨v j,by rw [hv,ite_eq_left rfl],rfl⟩
    have eig : X * P i = p i • P i := by rw [e]; exact spectral_mul v p hv i
    have same (j) : X * P j = p i • P j := by
      obtain ⟨U,hu,fix,act⟩ := move _ (pure i) _ (pure j)
      have f := congrArg (conjN U) eig
      rwa [conj_mul hu,fix,act,map_smul,act] at f
    have sum : ∑ j, P j = 1 := (ortho_iff_sum v).mp hv
    refine ⟨p i,?_⟩
    calc
      X = X * ∑ j, P j := by rw [sum, mul_one]
      _ = ∑ j, p i • P j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => same j
      _ = p i • (1 : A) := by rw [← Finset.smul_sum,sum]

end Invariance

variable {n : ℕ} {ι : Type}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix.unitaryGroup (Fin n) ℂ
local notation "EndM" => M →L[ℝ] M

/-- Compare a matrix representation with exactly the actual changes
on the real span of the normalized preparations. -/
def Realizes {H : Type*} [Group H] (O : Operations (Space n)) (ρ : H →* EndM) : Prop :=
  (∀ g ∈ O.changes, ∃ u : H, ∀ x, (g x).val = ρ u x.val) ∧
  (∀ u : H, ∃ g ∈ O.changes, ∀ x, (g x).val = ρ u x.val)

theorem full {O : Operations (Space n)} (eq : O.changes = (family n).changes) :
    Realizes O (controls n) := by
  unfold Realizes
  rw [eq]
  exact ⟨fun g => (MatrixControlPaths.actual n g).mp,fun u =>
    ⟨turn u.val,⟨_,Matrix.mem_unitaryGroup_iff'.mp u.property,rfl⟩,fun _ => rfl⟩⟩

def stabilizer (S : Set ι) (x : ι → Space n) : Subgroup G where
  carrier := {u | ∀ i ∈ S, controls n u (x i).val = (x i).val}
  one_mem' := fun _ _ => by rw [map_one]; rfl
  mul_mem' := by
    intro g h a b i hi
    rw [map_mul,mul_apply_eq_comp,b i hi,a i hi]
  inv_mem' := by
    intro g a i hi
    calc
      _ = controls n g⁻¹ (controls n g (x i).val) := congrArg _ (a i hi).symm
      _ = (x i).val := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl

def action (S : Set ι) (x : ι → Space n) : stabilizer S x →* EndM :=
  (controls n).comp (stabilizer S x).subtype

theorem actual (S : Set ι) (x : ι → Space n) :
    Realizes (fixing S x) (action S x) := by
  constructor
  · rintro g ⟨hg,fix⟩
    obtain ⟨u,h⟩ := (MatrixControlPaths.actual n g).mp hg
    exact ⟨⟨u,fun i hi => (h _).symm.trans (congrArg Subtype.val (fix i hi))⟩,h⟩
  · intro u
    exact ⟨turn u.val.val,⟨⟨_,Matrix.mem_unitaryGroup_iff'.mp u.val.property,rfl⟩,
      fun i hi => Subtype.ext (u.property i hi)⟩,fun _ => rfl⟩

theorem compact (S : Set ι) (x : ι → Space n) (hn : 1 ≤ n) :
    IsCompact (range (action S x)) := by
  have eq : range (action S x) = range (controls n) ∩
      ⋂ i ∈ S, {f : EndM | f (x i).val = (x i).val} := by
    ext f
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨⟨u.val,rfl⟩,u.property⟩
    · rintro ⟨⟨u,rfl⟩,h⟩
      exact ⟨⟨u,h⟩,rfl⟩
  rw [eq]
  apply (compact_image n hn).inter_right
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (Continuous.clm_apply continuous_id continuous_const) continuous_const

/-- No reparametrization of the actual controls can move between
all pure preparations when a nonscalar observable is fixed. -/
theorem scalar {H : Type*} [Group H] {O : Operations (Space n)} {ρ : H →* EndM}
    (sub : O.changes ≤ (family n).changes) (actual : Realizes O ρ)
    (move : ∀ P ∈ (densities (Fin n)).extremePoints ℝ,
      ∀ Q ∈ (densities (Fin n)).extremePoints ℝ, ∃ u, ρ u P = Q)
    {X : Space n} (fix : ∀ g ∈ O.changes, g X = X) :
    ∃ c : ℝ, X.val = c • (1 : M) := by
  apply scalar_of_motion ((mem_span_iff _).mp X.property)
  intro P hp Q hq
  obtain ⟨u,hu⟩ := move P hp Q hq
  obtain ⟨g,hg,act⟩ := actual.2 u
  obtain ⟨U,hU,rfl⟩ := sub hg
  let x : Space n := ⟨P,hermitian_mem_span hp.1.1.isHermitian⟩
  exact ⟨U,hU,congrArg Subtype.val (fix _ hg),(act x).trans hu⟩

theorem fix_scalar {X : Space n} (hx : ∃ c : ℝ, X.val = c • (1 : M))
    {g} (hg : g ∈ (family n).changes) : g X = X := by
  obtain ⟨U,hu,rfl⟩ := hg
  obtain ⟨c,hc⟩ := hx
  apply Subtype.ext
  change conjN U X.val = X.val
  rw [hc,map_smul,conjN_apply,mul_one,mul_eq_one_comm.mp hu]

theorem all_of_motion {S : Set ι} {x : ι → Space n} {H : Type*} [Group H] {ρ : H →* EndM}
    (actual : Realizes (fixing S x) ρ)
    (move : ∀ P ∈ (densities (Fin n)).extremePoints ℝ,
      ∀ Q ∈ (densities (Fin n)).extremePoints ℝ, ∃ u, ρ u P = Q) :
    (fixing S x).changes = (family n).changes := by
  have sub : (fixing S x).changes ≤ (family n).changes := fun _ h => h.1
  refine le_antisymm sub fun g hg => ⟨hg,fun i hi => ?_⟩
  exact fix_scalar (scalar sub actual move fun _ h => h.2 i hi) hg

theorem bit_proper : ¬ (family 2).changes ≤ bit.changes := by
  intro h
  have unit : Qubit.σzᴴ * Qubit.σz = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Qubit.σz,Matrix.one_apply]
  have a := bit_fixed (h (show turn Qubit.σz ∈ (family 2).changes from ⟨_,unit,rfl⟩))
  have e := congrArg (fun z : Space 2 => z.val 0 1) a
  change (Qubit.σz * Qubit.ρ 1 0 0 * Qubit.σzᴴ) 0 1 = Qubit.ρ 1 0 0 0 1 at e
  norm_num [Matrix.mul_apply,Fin.sum_univ_two,Qubit.σz,Qubit.ρ_eq] at e

end
end Theory.FixedObservables
