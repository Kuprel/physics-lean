import math.D3Hops
import math.OscillatorUnitary

/-!
# The diagram metric

Keep the integrated brane norm. Coordinates for the signed jumps
have a diagonal weight, the product of level factorials divided by
its vacuum value. It agrees with the independently calculated
determinant norm relative to the filled sea.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater CompletedFock
open scoped Classical InnerProductSpace ComplexConjugate
variable {N : ℕ}

def magnitude (a : Diagram N) : ℂ := Real.sqrt (unsigned (levels a) / unsigned (base N))
def signal (N : ℕ) : Table N →ₗ[ℂ] States (positiveCharge (N := N)) :=
  Finsupp.linearCombination ℂ fun a => magnitude a • BosonLevels.basis a

theorem positive_product (s : Levels N) : 0 < unsigned s := Finset.prod_pos fun _ _ => by positivity

theorem magnitude_ne (a : Diagram N) : magnitude a ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (div_pos (positive_product _) (positive_product _))).ne'

theorem magnitude_sq (a : Diagram N) :
    conj (magnitude a) * magnitude a = (unsigned (levels a):ℂ) / (unsigned (base N):ℂ) := by
  rw [magnitude,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Real.sq_sqrt
    (div_nonneg (positive_product _).le (positive_product _).le),Complex.ofReal_div]

theorem signal_ket (a : Diagram N) : signal N (ket a) = magnitude a • BosonLevels.basis a := by
  simp [signal,ket,Finsupp.linearCombination_single]

theorem signal_read (x : Table N) (a : Diagram N) : signal N x a = x a * magnitude a := by
  induction x using table_induction with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy,add_mul]
  | scale c x h => simp [map_smul,h,mul_assoc]
  | atom b =>
    by_cases e : a = b
    · subst b
      rw [signal_ket,← BosonLevels.read_basis,inner_smul_right,
        inner_self_eq_one_of_norm_eq_one (BosonLevels.orthonormal.1 _)]
      simp [ket]
    rw [signal_ket,← BosonLevels.read_basis,inner_smul_right,
      BosonLevels.orthonormal.2 e,ket,Finsupp.single_eq_of_ne e,zero_mul,mul_zero]

theorem signal_injective : Function.Injective (signal N) := by
  intro x y e
  ext a
  apply mul_right_cancel₀ (magnitude_ne a)
  rw [← signal_read,← signal_read,e]

theorem separate {a b : Diagram N} (ne : a ≠ b) :
    ⟪embed (state a),embed (state b)⟫_ℂ = 0 := by
  have u : ¬ ∀ i, ∃ j, levels b i = levels a j := fun e => ne (same_set b a e).symm
  push Not at u
  obtain ⟨i,h⟩ := u
  exact Slater.disjoint (j := i) (fun j => (h j).symm)

theorem gram_ket (a b : Diagram N) :
    ⟪signal N (ket a),signal N (ket b)⟫_ℂ * ⟪embed (sea N),embed (sea N)⟫_ℂ =
    ⟪embed (expand N (ket a)),embed (expand N (ket b))⟫_ℂ := by
  rw [signal_ket,signal_ket,expand_ket,expand_ket,inner_smul_left,inner_smul_right]
  by_cases e : a = b
  · subst b
    rw [inner_self_eq_one_of_norm_eq_one (BosonLevels.orthonormal.1 _),mul_one,magnitude_sq,
      sea_norm,state,det_norm (strict a).injective]
    have u := Complex.ofReal_ne_zero.mpr (positive_product (base N)).ne'
    field_simp
  rw [BosonLevels.orthonormal.2 e,separate e,mul_zero,mul_zero,zero_mul]

theorem gram (x y : Table N) :
    ⟪signal N x,signal N y⟫_ℂ * ⟪embed (sea N),embed (sea N)⟫_ℂ =
    ⟪embed (expand N x),embed (expand N y)⟫_ℂ := by
  induction x using table_induction with
  | zero => simp
  | add x z hx hz => simp only [map_add,inner_add_left,add_mul,hx,hz]
  | scale c x hx => simp only [map_smul,inner_smul_left,mul_assoc,hx]
  | atom a =>
    induction y using table_induction with
    | zero => simp
    | add y z hy hz => simp only [map_add,inner_add_right,add_mul,hy,hz]
    | scale c y hy => simp only [map_smul,inner_smul_right,mul_assoc,hy]
    | atom b => exact gram_ket a b

theorem faithful : Function.Injective (expand N) := by
  intro x y h
  have d := gram (x-y) (x-y)
  rw [map_sub (expand N),h,sub_self,map_zero,inner_zero_left,mul_eq_zero,inner_self_eq_zero,inner_self_eq_zero] at d
  exact sub_eq_zero.mp (signal_injective
    ((d.resolve_right (sea_vector_ne N)).trans
      (map_zero _).symm))

end
end Theory.Giant.Sea
