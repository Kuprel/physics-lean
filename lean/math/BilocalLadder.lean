import math.PairKernels
import math.WordOperators

/-!
# Creation and annihilation on arbitrary bilocal words

Creation prepends an insertion. Annihilation sums all single-vertex
removals and all reconnections of distinct vertices. The latter have
weight 1/(2D) at finite colour. At t = 0 only removals survive.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open SingletMinor SingletFamilies WordOperators Submodule
open scoped InnerProductSpace

variable {I H K L : Type} {k l : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

def prepend (z : Fin 2 → I) (p : Slots k → I) : More k → I :=
  fun a => Fin.cases (z a.2) (fun i => p (i,a.2)) a.1

def create (z : Fin 2 → I) (f : Prep I → K) (p : Prep I) :=
  f ⟨p.1+1,prepend z p.2⟩

def tip (x : I → H) (z : Fin 2 → I) : More k → H := fun i => x (z i.2)

def erasePair (t : ℂ) (x : I → H) (z : Fin 2 → I) (f : Prep I → K)
    (q : More k → I) : K :=
  ∑ a : More k, (((2:ℂ)⁻¹ * closeValue (tip x z) (x ∘ q) a) • f ⟨k,survivor q a⟩ +
    ∑ j : Slots k, ((2:ℂ)⁻¹ * t * tieValue (tip x z) (x ∘ q) a j) • f ⟨k,connect q a j⟩)

def annihilate (t : ℂ) (x : I → H) (z : Fin 2 → I) (f : Prep I → K) : Prep I → K
  | ⟨0,_⟩ => 0
  | ⟨_+1,q⟩ => erasePair t x z f q

variable {t : ℂ} {x : I → H} (z : Fin 2 → I) {f : Prep I → K}

theorem test_equal (s : Realizes t x f) (p : Slots k → I) (q : More k → I) :
    ⟪create z f ⟨k,p⟩,f ⟨k+1,q⟩⟫_ℂ = ⟪f ⟨k,p⟩,erasePair t x z f q⟫_ℂ := by
  rw [create,s.same,peel_kernel,erasePair,inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_add_right,inner_smul_right,inner_sum,s.same]
  simp only [inner_smul_right,s.same]
  rfl

theorem test_other (s : Realizes t x f) (p : Slots k → I) (q : More l → I) (a : k ≠ l) :
    ⟪f ⟨k,p⟩,erasePair t x z f q⟫_ℂ = 0 := by
  simp only [erasePair,inner_sum,inner_add_right,inner_smul_right,s.distinct _ _ a,
    mul_zero,Finset.sum_const_zero,add_zero]

theorem test (s : Realizes t x f) : tested f (create z f) (annihilate t x z f) := by
  rintro ⟨k,p⟩ ⟨(_|l),q⟩
  · rw [create,annihilate,inner_zero_right]
    exact s.distinct _ _ (Nat.succ_ne_zero _)
  rw [annihilate]
  by_cases a : k = l
  · subst l
    exact test_equal z s p q
  rw [test_other z s p q a,create]
  exact s.distinct _ _ (Nat.succ.inj.mt a)

theorem in_span (t : ℂ) (x : I → H) (p : Prep I) : annihilate t x z f p ∈ core f := by
  obtain ⟨(_|k),p⟩ := p
  · rw [annihilate]
    exact zero_mem _
  rw [annihilate,erasePair]
  exact sum_mem fun a _ => add_mem ((core f).smul_mem _ (subset_span ⟨_,rfl⟩))
    (sum_mem fun j _ => (core f).smul_mem _ (subset_span ⟨_,rfl⟩))

variable {g : Prep I → L} {U : K ≃ₗᵢ[ℂ] L}

theorem create_map (e : ∀ p, U (f p) = g p) (p : Prep I) :
    U (create z f p) = create z g p := e _

theorem annihilate_map (e : ∀ p, U (f p) = g p) (t : ℂ) (x : I → H) (p : Prep I) :
    U (annihilate t x z f p) = annihilate t x z g p := by
  obtain ⟨(_|k),p⟩ := p
  · simp only [annihilate,map_zero]
  simp only [annihilate,erasePair,map_sum,map_add,map_smul,e]

end
end Theory.PairRemoval
