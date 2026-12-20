import math.D3Corners
import Mathlib.Data.Finset.Sort

/-!
# Oriented diagrams and antisymmetric polynomials

An unsorted list with a collision gives zero. Otherwise it encodes
a unique diagram and a permutation sign. All sorting and signs
are specified before realization by a Slater determinant.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Finset Equiv
open scoped Classical

abbrev Table (N : ℕ) := Diagram N →₀ ℂ

variable {N : ℕ}

def ket (a : Diagram N) : Table N := Finsupp.single a 1

theorem label_injective : Function.Injective (levels (N := N)) :=
  fun _ _ h => (fill N).injective (Subtype.ext h)

theorem same_set (a b : Diagram N) (h : ∀ i, ∃ j, levels a i = levels b j) :
    a = b := by
  let S := univ.image (levels b)
  have c : S.card = N := by
    unfold S
    rw [card_image_of_injective _ (strict b).injective,card_univ,Fintype.card_fin]
  apply label_injective
  refine (orderEmbOfFin_unique c ?_ (strict a)).trans (orderEmbOfFin_unique c ?_ (strict b)).symm
  · intro i
    obtain ⟨j,e⟩ := h i
    exact mem_image.mpr ⟨j,mem_univ _,e.symm⟩
  intro j
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem order_exists {s : Levels N} (h : Function.Injective s) :
    ∃ p : Diagram N × Perm (Fin N), s = levels p.1 ∘ p.2 := by
  let S := univ.image s
  have c : S.card = N := by
    unfold S
    rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]
  obtain ⟨a,d⟩ := (fill N).surjective ⟨_,(S.orderEmbOfFin c).strictMono⟩
  have hit (i : Fin N) : s i ∈ Set.range (levels a) := by
    rw [levels,d]
    change s i ∈ Set.range (S.orderEmbOfFin c)
    rw [range_orderEmbOfFin]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  choose f g using hit
  have u : Function.Injective f := fun i j e => h ((g i).symm.trans
    ((congrArg (levels a) e).trans (g j)))
  exact ⟨(a,Equiv.ofBijective f ⟨u,Finite.surjective_of_injective u⟩),funext fun i => (g i).symm⟩

def sign (σ : Perm (Fin N)) : ℂ := ((σ.sign:ℤ) : ℂ)

def arrange (s : Levels N) : Table N :=
  if h : Function.Injective s then
    let z := (order_exists h).choose
    sign z.2 • ket z.1
  else 0

def expand (N : ℕ) : Table N →ₗ[ℂ] MatrixOscillator.Poly (Fin N) := Finsupp.linearCombination ℂ state

theorem expand_ket (a : Diagram N) : expand N (ket a) = state a := by
  simp [expand,ket,Finsupp.linearCombination_single]

theorem expand_arrange (s : Levels N) : expand N (arrange s) = det s := by
  rw [arrange]
  split_ifs with h
  · let z := (order_exists h).choose
    change expand N (sign z.2 • ket z.1) = _
    rw [map_smul,expand_ket,(order_exists h).choose_spec,permute]
    rcases Int.units_eq_one_or z.2.sign with e|e <;>
      change sign z.2 • state z.1 = z.2.sign * state z.1 <;>
      simp [sign,e]
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,u⟩ := h
  rw [map_zero,collision u e]

theorem antisymmetric (x : Table N) : Alternating (expand N x) := by
  induction x using Finsupp.induction_linear with
  | zero => intro σ; rw [map_zero,map_zero,mul_zero]
  | add x y hx hy => intro σ; rw [map_add,map_add,hx σ,hy σ,mul_add]
  | single a c =>
    intro σ
    rw [expand,Finsupp.linearCombination_single,state,map_smul,anti,mul_smul_comm]

end
end Theory.Giant.Sea
