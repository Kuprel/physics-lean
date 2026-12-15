import FromAxioms.ParticleWords
import FromAxioms.CyclicIsometry

/-!
# The one-particle Hilbert space and the vacuum

Every separable Hilbert space supplies countably many modes, possibly
finitely many or none. For either exchange law its one-particle sector
is the original space, and its zero-particle sector is a single line.
-/
namespace FromAxioms.FockLayers

open DiagonalEnergy ExchangeSpace
open scoped InnerProductSpace
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem countable [TopologicalSpace.SeparableSpace E] (b : HilbertBasis M ℂ E) :
    Countable M := by
  have d : (Set.univ : Set M).PairwiseDisjoint (fun i => Metric.ball (b i) (1/2)) := by
    intro i _ j _ hij
    apply Metric.ball_disjoint_ball
    have h := norm_inner_le_norm (𝕜 := ℂ) (b i) (b i - b j)
    rw [inner_sub_right, b.orthonormal.2 hij, sub_zero, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i] at h
    rw [dist_eq_norm]
    norm_num at h ⊢
    exact h
  exact Set.countable_univ_iff.mp (d.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun _ _ => Metric.nonempty_ball.mpr (by norm_num)))

theorem modes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    ∃ s : Set E, Countable s ∧ Nonempty (HilbertBasis s ℂ E) := by
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ E
  exact ⟨s,countable b,⟨b⟩⟩

def layer (M : Type*) (ε : ℂ) (n : ℕ) : Submodule ℂ (sector M ε) where
  carrier := {x | ∀ w : List M, w.length ≠ n → x.val w = 0}
  zero_mem' := by intros w _; rfl
  add_mem' {x y} hx hy := by
    intro w hw
    change x.val w + y.val w = 0
    rw [hx w hw, hy w hw, add_zero]
  smul_mem' c x hx := by
    intro w hw
    change c * x.val w = 0
    rw [hx w hw, mul_zero]

theorem closed (M : Type*) (ε : ℂ) (n : ℕ) :
    IsClosed (layer M ε n : Set (sector M ε)) := by
  have e : (layer M ε n : Set (sector M ε)) =
      ⋂ w : List M, ⋂ _ : w.length ≠ n, {x : sector M ε | x.val w = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_eq ((eval_cont w).comp continuous_subtype_val) continuous_const

instance (M : Type*) (ε : ℂ) (n : ℕ) : CompleteSpace (layer M ε n) :=
  (closed M ε n).completeSpace_coe

variable [DecidableEq M] (ε : ℂ)

def shortWord (w : List M) (h : w.length ≤ 1) : layer M ε w.length := by
  have z (v : List M) (hv : v.length ≠ w.length) : ket w 1 v = 0 :=
    lp.single_apply_ne _ _ _ (fun e => hv (congrArg List.length e))
  refine ⟨⟨ket w 1, ?_⟩, z⟩
  intro p a b q
  rw [z _ (by simp only [List.length_append, List.length_cons]; omega),
    z _ (by simp only [List.length_append, List.length_cons]; omega), mul_zero]

def vacuum (M : Type*) [DecidableEq M] (ε : ℂ) : layer M ε 0 :=
  shortWord ε [] (by simp)

theorem normalized : ‖vacuum M ε‖ = 1 := by
  change ‖ket ([] : List M) 1‖ = 1
  rw [ket, lp.norm_single (by norm_num), norm_one]

theorem vacuum_unique (x : layer M ε 0) : x = (x.val.val []) • vacuum M ε := by
  apply Subtype.ext
  apply Subtype.ext
  apply lp.ext
  funext w
  change x.val.val w = x.val.val [] * ket [] 1 w
  cases w with
  | nil => simp [ket]
  | cons a w => rw [x.property _ (by simp)]; simp [ket, lp.single_apply]

def letter (i : M) : layer M ε 1 := shortWord ε [i] (by simp)

theorem orthonormal : Orthonormal ℂ (letter (M := M) ε) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change ⟪ket [i] 1, ket [j] 1⟫_ℂ = _
  simp [ket, lp.inner_single_left, RCLike.inner_apply, lp.single_apply, Pi.single_apply]

theorem total : CyclicIsometry.Total (letter (M := M) ε) := by
  intro x hx
  apply Subtype.ext
  apply Subtype.ext
  apply lp.ext
  funext w
  change x.val.val w = 0
  by_cases e : w.length = 1
  · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp e
    have h := hx i
    change ⟪ket [i] 1,x.val.val⟫_ℂ = 0 at h
    simpa [ket, lp.inner_single_left, RCLike.inner_apply] using h
  · exact x.property w e

open Submodule in
theorem orthogonal {J K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {v : J → K}
    (h : CyclicIsometry.Total v) : (span ℂ (Set.range v))ᗮ = ⊥ :=
  eq_bot_iff.mpr fun x hx => h x fun i =>
    (mem_orthogonal _ _).mp hx _ (subset_span ⟨i,rfl⟩)

def singleBasis (M : Type*) [DecidableEq M] (ε : ℂ) : HilbertBasis M ℂ (layer M ε 1) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal ε) (orthogonal (total ε))

def identify (b : HilbertBasis M ℂ E) : E ≃ₗᵢ[ℂ] layer M ε 1 :=
  b.repr.trans (singleBasis M ε).repr.symm

theorem identify_basis (b : HilbertBasis M ℂ E) (i : M) : identify ε b (b i) = letter ε i := by
  rw [identify, LinearIsometryEquiv.trans_apply, b.repr_self,
    HilbertBasis.repr_symm_single, singleBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end
end FromAxioms.FockLayers
