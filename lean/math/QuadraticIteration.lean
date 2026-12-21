import math.QuadraticWords
import math.WordBounds
import math.WordRadius

/-!
# Uniform analytic estimates for sums of bilocals

Iterating a fixed insertion n times on a k-pair word costs at most
2^(k+n)(k+n)! times the input leg norms and the nth power
of the finite source size. These bounds do not use orthogonality
of the source modes.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators WordWeights CyclicIsometry
open SingletMinor (Slots)
open scoped InnerProductSpace ComplexConjugate

variable {H I K E Λ : Type} [Fintype Λ] {k n : ℕ} {m : ℝ}
  [NormedAddCommGroup H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : I → H} {t : ℂ} {f : Prep I → K}
  (z : Λ → Fin 2 → I) (a : Λ → ℂ)

def size (x : I → H) := ∑ i, 2 * ‖a i‖ * cost x (z i)

theorem nonneg_size (x : I → H) : 0 ≤ size z a x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (cost_nonneg _ _)

variable [InnerProductSpace ℂ H]

theorem one_step {L : K →ₗ[ℂ] E} (b : Bound x f L n m) (v : 0 ≤ m) (d : ‖t‖ ≤ 1)
    (p : Slots k → I) :
    ‖L (insertions z a t x f ⟨k,p⟩)‖ ≤
      scale (k+(n+1)) * (m * size z a x) * weight x p := by
  rw [insertions,map_sum,size,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_conj]
  refine (add_le_add (mul_le_mul_of_nonneg_left (b.create_le (z i) p) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (b.destroy_le v d (z i) p) (norm_nonneg _))).trans_eq ?_
  ring

variable (u : Total f) (v : Realizes t x f) (d : ‖t‖ ≤ 1) {c : ℂ}

include d in
theorem iterate (e : ‖c‖ = 1) (n : ℕ) :
    Bound x (input f) ((c • (symmetric z a u v).action)^n)
      n (size z a x ^ n) := by
  induction n with
  | zero =>
    intro k p
    rw [pow_zero,pow_zero,Module.End.one_apply,mul_one]
    exact base v d p
  | succ n ih =>
    intro k p
    rw [pow_succ,Module.End.mul_apply,LinearMap.smul_apply,lifted z a u v,map_smul,norm_smul,e,one_mul,
      pow_succ]
    exact one_step z a ih (pow_nonneg (nonneg_size _ _ _) _) d p

include d in
theorem uniform (e : ‖c‖ = 1) (p : Prep I) :
    AnalyticOrbit.Regular (radius (size z a x)) ((symmetric z a u v).iterates c p) := by
  obtain ⟨k,p⟩ := p
  exact regular (k := k) (nonneg_size z a x) (nonneg x p) (fun n => iterate z a u v d e n p)

variable [CompleteSpace K]

include u v d in
theorem self_adjoint : IsSelfAdjoint (field z a t x f).closure := by
  apply (symmetric z a u v).essential
  intro c e p
  exact ⟨_,radius_pos (nonneg_size z a x),uniform z a u v d
    (by rcases e with rfl|rfl <;> simp) p⟩

end
end Theory.QuadraticWords
