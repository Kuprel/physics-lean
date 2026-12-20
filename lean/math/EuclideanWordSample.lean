import math.EuclideanWordData
import math.CyclicDictionary

/-!
# Separated scalar data of a quantum system
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary WightmanDomain
open scoped InnerProductSpace

/-- One time step, a vacuum and bounded positive measurements.
Kernels, spectator states and degenerate vacua are allowed. -/
structure Sample (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : H →L[ℂ] H
  pos : T.IsPositive
  bound : ‖T‖ ≤ 1
  Ω : H
  normalized : ‖Ω‖ = 1
  fixed : T Ω = Ω
  A : X → H →L[ℂ] H
  positive : ∀ i, (A i).IsPositive
  contraction : ∀ i, ‖A i‖ ≤ 1

namespace Sample
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Sample X H)

def letter : Symbol X → H →L[ℂ] H
  | none => M.T
  | some i => M.T.comp ((M.A i).comp M.T)

abbrev letters (a : Symbol X) : H → H := M.letter a
abbrev state := word M.letters M.Ω
def table : Table X := response M.letters M.Ω
abbrev Cyclic := CyclicIsometry.Total M.state

theorem symmetric (x y : H) : ⟪M.T x,y⟫_ℂ = ⟪x,M.T y⟫_ℂ := M.pos.isSymmetric _ _

theorem paired : Paired M.letters id := by
  intro a x y
  cases a with
  | none => exact M.symmetric x y
  | some i =>
    change ⟪M.T (M.A i (M.T x)),y⟫_ℂ = ⟪x,M.T (M.A i (M.T y))⟫_ℂ
    rw [M.symmetric,← M.symmetric x]
    exact (M.positive i).isSymmetric _ _

theorem vacuum (w : List (Symbol X)) : M.table (w ++ [none]) = M.table w := by
  suffices M.state (w ++ [none]) = M.state w from congrArg (inner ℂ M.Ω) this
  induction w with
  | nil => exact M.fixed
  | cons a w ih => exact congrArg (M.letters a) ih

def vector : Packet X →ₗ[ℂ] H := Finsupp.linearCombination ℂ M.state

theorem vector_ket (w : List (Symbol X)) : M.vector (ket w) = M.state w := by
  simp [vector,ket,Finsupp.linearCombination_single]

theorem vector_prepend (a : Symbol X) (p : Packet X) :
    M.vector (prepend a p) = M.letter a (M.vector p) := by
  induction p using WightmanDomain.induction with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | smul c p hp => simp only [map_smul,hp]
  | word w => rw [prepend_ket,M.vector_ket,M.vector_ket]; rfl

theorem gram (p q : Packet X) :
    ⟪M.vector p,M.vector q⟫_ℂ = form M.table p q := by
  induction p using WightmanDomain.induction with
  | zero => simp
  | add p r hp hr => simp only [map_add,LinearMap.add_apply,inner_add_left,hp,hr]
  | smul c p hp => simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
      inner_smul_left,hp]
  | word w =>
    induction q using WightmanDomain.induction with
    | zero => simp
    | add p q hp hq => simp only [map_add,inner_add_right,hp,hq]
    | smul c p hp => simp only [map_smul,inner_smul_right,hp,smul_eq_mul]
    | word v =>
      rw [M.vector_ket,M.vector_ket,ket,ket,WightmanDomain.entry]
      simpa [table,state] using CyclicDictionary.gram (Ω := M.Ω) M.paired w v

theorem norm (p : Packet X) : ‖M.vector p‖ = size M.table p := by
  rw [size,← M.gram]
  exact norm_eq_sqrt_re_inner (𝕜 := ℂ) _

def probe : Symbol X → H →L[ℂ] H
  | none => M.T
  | some i => M.A i

theorem probe_positive (a : Symbol X) : (M.probe a).IsPositive := by
  cases a with
  | none => exact M.pos
  | some i => exact M.positive i

theorem probe_bound (a : Symbol X) : ‖M.probe a‖ ≤ 1 := by
  cases a with
  | none => exact M.bound
  | some i => exact M.contraction i

theorem pairing (a : Symbol X) (p q : Packet X) :
    entry M.table a p q =
      ⟪M.vector (prepare a p),M.probe a (M.vector (prepare a q))⟫_ℂ := by
  rw [entry,← M.gram,M.vector_prepend]
  cases a with
  | none => rfl
  | some i =>
    rw [prepare,M.vector_prepend,M.vector_prepend]
    exact (M.symmetric _ _).symm

theorem admissible : Admissible M.table where
  unit := by
    change ⟪M.Ω,M.Ω⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K,M.normalized]
    simp
  vacuum := M.vacuum
  positive p := by
    rw [← M.gram,inner_self_eq_norm_sq_to_K]
    generalize ‖M.vector p‖ = r
    change 0 ≤ ((r : ℂ) ^ 2).re ∧ ((r : ℂ) ^ 2).im = 0
    rw [← Complex.ofReal_pow]
    exact ⟨sq_nonneg _,rfl⟩
  nonneg a p := by
    rw [M.pairing]
    exact (M.probe_positive a).re_inner_nonneg_right _
  bound a p q := by
    rw [M.pairing,← M.norm,← M.norm]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (M.probe a).le_of_opNorm_le_of_le (M.probe_bound a) (le_refl _) |>.trans (one_mul _).le

end Sample

end
end Theory.EuclideanWord
