import math.PairRecursion
import math.ScalarRank

/-!
# The common normalized kernels on the two singlet spaces

Every bilocal label has two independent legs. Word lengths are
orthogonal and the normalization is (2D)^(-k/2) for k pairs.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open SingletClusters SingletMinor SingletLoops SingletFamilies
open BosonPermanent PacketFamily SingletLeading
open scoped InnerProductSpace

variable {H I K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {k l D : ℕ}

def kernel (t : ℂ) (v w : Slots k → H) := (2:ℂ)⁻¹ ^ k * series v w t

structure Realizes (t : ℂ) (x : I → H) (f : Prep I → K) : Prop where
  same : ∀ {k} (p q : Slots k → I), ⟪f ⟨k,p⟩,f ⟨k,q⟩⟫_ℂ = kernel t (x ∘ p) (x ∘ q)
  distinct : ∀ {k l} (p : Slots k → I) (q : Slots l → I), k ≠ l →
    ⟪f ⟨k,p⟩,f ⟨l,q⟩⟫_ℂ = 0

variable {t : ℂ} {x : I → H} {f : Prep I → K}

theorem realize_space (h : Realizes t x f) : Realizes t x (state f) :=
  ⟨fun p q => h.same p q,fun p q a => h.distinct p q a⟩

theorem peel_kernel (t : ℂ) (v w : More k → H) :
    kernel t v w =
      ∑ a : More k, ((2:ℂ)⁻¹ * closeValue v w a * kernel t (remove v) (survivor w a) +
        ∑ j : Slots k, ((2:ℂ)⁻¹ * t * tieValue v w a j) *
          kernel t (remove v) (connect w a j)) := by
  rw [kernel,recursion,pow_succ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_add,Finset.mul_sum]
  congr 1
  · rw [kernel]
    ring
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kernel]
  ring

variable [CompleteSpace H]

theorem packed (D : ℕ) (x : I → H) (p : Slots k → I) :
    collective D x ⟨k,p⟩ = weight 2 ^ k • scaled D (x ∘ p) := by
  simp only [collective,ScalarFamily.normalization,mul_pow,scaled,smul_smul]

theorem realize_collective (d : 0 < D) (x : I → H) :
    Realizes (D:ℂ)⁻¹ x (collective D x) := by
  constructor
  · intro k p q
    rw [packed,packed,ScalarPacking.twice_weight,exact_gram d,kernel]
  intro k l p q a
  rw [packed,packed,inner_smul_left,inner_smul_right,truncate,truncate,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,ScalarPacking.separate _ _ a,
    mul_zero,Finset.sum_const_zero]

theorem realize_boundary (d : 0 < D) (x : I → H) :
    Realizes (D:ℂ)⁻¹ x (boundary D x) := by
  have h := realize_collective d x
  constructor
  · intro k p q
    rw [← matching]
    exact h.same p q
  intro k l p q a
  rw [← matching]
  exact h.distinct p q a

end
end Theory.PairRemoval
