import math.WordSummation
import math.BilocalBinomial

/-!
# The exponential of a bilocal creation operator on the vacuum

An infinite superposition of repeated quadratic insertions converges
on an explicit disk. Its matrix elements are the full binomial kernel.
All colours are included and the two spaces have the same answer.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open SingletFamilies WordSummation Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {I H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {D : ℕ} {x : I → H} {f : Prep I → K} {g : Prep I → L}
  {i j : I} {z w : ℂ}

def part (f : Prep I → K) (i : I) (z : ℂ) (k : ℕ) :=
  (z^k / (k.factorial:ℂ)) • f (tower i k)

def coherent (f : Prep I → K) (i : I) (z : ℂ) := ∑' k, part f i z k

def overlap (u v : H) (z w : ℂ) := conj z * w * ⟪u,v⟫_ℂ ^ 2

def allowed (D : ℕ) (u : H) (z : ℂ) :=
  ‖2/(D:ℂ)‖ * (‖z‖ * ‖u‖ ^ 2)^2 < 1

theorem disk {u v : H} (p : allowed D u z) (q : allowed D v w) :
    ‖2/(D:ℂ)*overlap u v z w‖ < 1 := by
  rw [norm_mul,overlap,norm_mul,norm_mul,RCLike.norm_conj,norm_pow]
  let a := ‖z‖ * ‖u‖ ^ 2
  let b := ‖w‖ * ‖v‖ ^ 2
  have c := norm_inner_le_norm (𝕜 := ℂ) u v
  have e : ‖z‖ * ‖w‖ * ‖⟪u,v⟫_ℂ‖^2 ≤ a*b := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) c 2) (by positivity)).trans_eq ?_
    unfold a b
    ring
  have r : ‖2/(D:ℂ)‖ * (a*b) < 1 := by
    change ‖2/(D:ℂ)‖ * a^2 < 1 at p
    change ‖2/(D:ℂ)‖ * b^2 < 1 at q
    linarith only [p,q,mul_nonneg (norm_nonneg (2/(D:ℂ))) (sq_nonneg (a-b))]
  exact (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans_lt r

variable (s : Realizes (D:ℂ)⁻¹ x f)
include s

theorem off_diagonal (i j : I) (z w : ℂ) (a b : ℕ) (h : a ≠ b) :
    ⟪part f i z a,part f j w b⟫_ℂ = 0 := by
  rw [part,part,inner_smul_left,inner_smul_right,tower,tower,s.distinct _ _ h,mul_zero,mul_zero]

theorem term_inner (i j : I) (z w : ℂ) (k : ℕ) :
    ⟪part f i z k,part f j w k⟫_ℂ =
      pairFactor (D:ℂ)⁻¹ k * (overlap (x i) (x j) z w)^k / (k.factorial:ℂ) := by
  rw [part,part,inner_smul_left,inner_smul_right,tower_inner s,map_div₀,map_pow,map_natCast,
    overlap,mul_pow,mul_pow,pow_mul]
  have e : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

theorem scalar_sum (d : 0 < D) (p : allowed D (x i) z) (q : allowed D (x j) w) :
    HasSum (fun k => ⟪part f i z k,part f j w k⟫_ℂ)
      (1 / (1-2/(D:ℂ)*overlap (x i) (x j) z w) ^ ((D:ℂ)/2)) := by
  simp_rw [term_inner s]
  exact generated d (disk p q)

variable [CompleteSpace K]

theorem converges (d : 0 < D) (p : allowed D (x i) z) : Summable (part f i z) :=
  WordSummation.complex_squares (off_diagonal s i i z z) (scalar_sum s d p p).summable

theorem coherent_inner (d : 0 < D) (p : allowed D (x i) z) (q : allowed D (x j) w) :
    ⟪coherent f i z,coherent f j w⟫_ℂ =
      1 / (1-2/(D:ℂ)*overlap (x i) (x j) z w) ^ ((D:ℂ)/2) :=
  (diagonal (off_diagonal s i j z w) (converges s d p) (converges s d q)).unique
    (scalar_sum s d p q)

theorem coherent_map {U : K ≃ₗᵢ[ℂ] L} (e : ∀ a, U (f a) = g a)
    (d : 0 < D) (p : allowed D (x i) z) : U (coherent f i z) = coherent g i z := by
  have a := ((converges s d p).hasSum.mapL U.toLinearIsometry.toContinuousLinearMap).tsum_eq
  change (∑' k, U (part f i z k)) = U (coherent f i z) at a
  rw [← a,coherent]
  exact tsum_congr fun k => by rw [part,part,map_smul,e]

end
end Theory.PairRemoval
