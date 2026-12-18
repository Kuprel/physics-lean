import math.RelativeEntropy
import math.Universal

/-!
# Finite quantum channels

Start with a complex-linear, completely positive, trace-preserving map.
Factoring its Choi matrix supplies rectangular Kraus operators. Their
completeness relation implies both Schwarz inequalities for the dual map.
-/

namespace Theory.QuantumChannels

open Matrix Universal RelativeEntropy
open scoped ComplexOrder MatrixOrder
noncomputable section

universe u v
variable {n : Type u} {m : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}

/-- Apply the channel to the second register of each block. -/
def amplify (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) {r : Type*}
    (X : Matrix (r × n) (r × n) ℂ) : Matrix (r × m) (r × m) ℂ :=
  Matrix.of fun i j => Φ (X.submatrix (Prod.mk i.1) (Prod.mk j.1)) i.2 j.2

/-- Complete positivity tests every finite ancilla, including a copy
of the input space. -/
structure IsChannel (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop where
  cp : ∀ (r : Type u) [Fintype r] (X : Matrix (r × n) (r × n) ℂ),
    X.PosSemidef → (amplify Φ X).PosSemidef
  tp : ∀ ρ, (Φ ρ).trace = ρ.trace

/-- Operator sum on states and its dual on observables. -/
def evolve {ι : Type*} [Fintype ι] (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) :=
  ∑ i, K i * ρ * (K i)ᴴ

def pull {ι : Type*} [Fintype ι] (K : ι → Matrix m n ℂ) (X : Matrix m m ℂ) :=
  ∑ i, (K i)ᴴ * X * K i

variable {ι : Type*} [Fintype ι]

omit [DecidableEq n] [DecidableEq m] in
theorem pairing (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) (X : Matrix m m ℂ) :
    (evolve K ρ * X).trace = (ρ * pull K X).trace := by
  rw [evolve, pull, Matrix.sum_mul, Matrix.mul_sum, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc (K i), Matrix.mul_assoc (K i), trace_mul_comm (K i)]
  simp only [Matrix.mul_assoc]

private theorem completeness (K : ι → Matrix m n ℂ)
    (ht : ∀ ρ, (evolve K ρ).trace = ρ.trace) :
    ∑ i, (K i)ᴴ * K i = 1 := by
  have h (ρ : Matrix n n ℂ) : ((∑ i, (K i)ᴴ * K i) * ρ).trace = ((1 : Matrix n n ℂ) * ρ).trace := by
    have hp := pairing K ρ 1
    simp only [pull, Matrix.mul_one, ht] at hp
    rw [trace_mul_comm, ← hp, Matrix.one_mul]
  ext i j
  have e := h (single j i 1)
  rw [trace_mul_single, trace_mul_single] at e
  simpa using e

/-- Choi factorization derives the operator sum from complete positivity.
The number of operators is at most the product of the dimensions. -/
theorem IsChannel.kraus (h : IsChannel Φ) :
    ∃ K : n × m → Matrix m n ℂ, (∑ i, (K i)ᴴ * K i) = 1 ∧ ∀ ρ, Φ ρ = evolve K ρ := by
  let Ω : n × n → ℂ := fun i => if i.1 = i.2 then 1 else 0
  let C := amplify Φ (ketbra Ω Ω)
  have hc : C.PosSemidef := h.cp n _ (ketbra_posSemidef Ω)
  let D := CFC.sqrt C
  have hd : D * Dᴴ = C := by
    have he : Dᴴ = D := (CFC.sqrt_nonneg C).posSemidef.isHermitian
    rw [he]
    exact CFC.sqrt_mul_sqrt_self C hc.nonneg
  let K := fun k : n × m => Matrix.of fun a i => D (i, a) k
  have unit (i j : n) : Φ (single i j 1) = evolve K (single i j 1) := by
    have block : (ketbra Ω Ω).submatrix (Prod.mk i) (Prod.mk j) = single i j 1 := by
      ext r s
      by_cases hr : i = r <;> simp [ketbra_apply, Ω, single_apply, hr]
    ext a b
    have eq : Φ (single i j 1) a b = C (i,a) (j,b) := by
      simp only [C, amplify, of_apply, block]
    rw [eq, ← hd, evolve, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.mul_apply, single_apply, K, ite_and]
  have e (ρ : Matrix n n ℂ) : Φ ρ = evolve K ρ := by
    nth_rw 1 [matrix_eq_sum_single ρ]
    have cell (i j : n) : Φ (single i j (ρ i j)) = (ρ i j) • evolve K (single i j 1) := by
      rw [← unit, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [map_sum, cell, evolve, Finset.smul_sum]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have expand : (∑ i, ∑ j, (ρ i j) • single i j (1 : ℂ)) = ρ := by
      simp only [Matrix.smul_single, smul_eq_mul, mul_one]
      exact (matrix_eq_sum_single _).symm
    conv_rhs => rw [← expand]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨K, completeness K (fun ρ => (congrArg Matrix.trace (e ρ)).symm.trans (h.tp ρ)), e⟩

omit [DecidableEq n] [DecidableEq m] in
theorem evolve_pos (K : ι → Matrix m n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (evolve K ρ).PosSemidef :=
  posSemidef_sum _ fun i _ => hρ.mul_mul_conjTranspose_same (K i)

omit [DecidableEq n] [DecidableEq m] in
theorem pull_pos (K : ι → Matrix m n ℂ) {X : Matrix m m ℂ} (hx : X.PosSemidef) :
    (pull K X).PosSemidef :=
  posSemidef_sum _ fun i _ => hx.conjTranspose_mul_mul_same (K i)

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
theorem pull_star (K : ι → Matrix m n ℂ) (X : Matrix m m ℂ) :
    pull K Xᴴ = (pull K X)ᴴ := by
  simp only [pull, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq m] in
/-- The difference in Schwarz's inequality is a sum of squares. -/
theorem schwarz {K : ι → Matrix m n ℂ} (hk : ∑ i, (K i)ᴴ * K i = 1) (X : Matrix m m ℂ) :
    (pull K (Xᴴ * X) - (pull K X)ᴴ * pull K X).PosSemidef := by
  let Y := pull K X
  let Z := fun i => X * K i - K i * Y
  have cell i : (Z i)ᴴ * Z i =
      (K i)ᴴ * (Xᴴ * X) * K i - ((K i)ᴴ * X * K i)ᴴ * Y -
      Yᴴ * ((K i)ᴴ * X * K i) + Yᴴ * ((K i)ᴴ * K i) * Y := by
    simp only [Z, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h : (∑ i, (Z i)ᴴ * Z i).PosSemidef :=
    posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self (Z i)
  simp only [cell, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul,
    ← Matrix.mul_sum, ← conjTranspose_sum, hk, Matrix.mul_one] at h
  change (pull K (Xᴴ * X) - Yᴴ * Y - Yᴴ * Y + Yᴴ * Y).PosSemidef at h
  rwa [sub_add_cancel] at h

omit [DecidableEq n] [DecidableEq m] in
theorem support_evolve (K : ι → Matrix m n ℂ) {ρ σ : Matrix n n ℂ} (hs : Supported ρ σ) :
    Supported (evolve K ρ) (evolve K σ) := by
  intro X hx hz
  rw [pairing] at hz ⊢
  exact hs _ (pull_pos K hx) hz

open StrongSubadditivity

variable {ρ σ : Matrix n n ℂ} {K : ι → Matrix m n ℂ}

omit [DecidableEq m] in
/-- Pulling back an output test can only improve its quadratic score. -/
theorem pull_test_le (hk : ∑ i, (K i)ᴴ * K i = 1) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (X : Matrix m m ℂ) :
    quadraticTest (evolve K ρ) (evolve K σ) t X ≤ quadraticTest ρ σ t (pull K X) := by
  have hs := schwarz hk Xᴴ
  rw [conjTranspose_conjTranspose, pull_star, conjTranspose_conjTranspose] at hs
  have ha := (Capacity.trace_mul_posSemidef_nonneg ρ _ hρ hs).1
  have hb := (Capacity.trace_mul_posSemidef_nonneg σ _ hσ (schwarz hk X)).1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, sub_nonneg] at ha hb
  have htr : (evolve K ρ).trace = ρ.trace := by
    rw [evolve, trace_sum]
    exact Locc.trace_kraus_rect K ρ hk
  unfold quadraticTest
  rw [pairing, pairing, pairing, htr]
  exact sub_le_sub le_rfl (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2.le))
    (mul_le_mul_of_nonneg_left hb ht.1.le))

/-- Data processing in operator-sum form. A support failure in the input
makes the right side infinite. In the finite case, pull each optimizing
output test back to an admissible input test. -/
theorem kraus_data_processing (hk : ∑ i, (K i)ᴴ * K i = 1)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (evolve K ρ) (evolve K σ) ≤ relativeEntropy ρ σ := by
  by_cases hs : Supported ρ σ
  · obtain ⟨f, hf, ef, mf⟩ := variational hρ hσ hs
    obtain ⟨g, hg, eg, mg⟩ := variational (evolve_pos K hρ) (evolve_pos K hσ) (support_evolve K hs)
    rw [ef, eg, EReal.coe_le_coe_iff]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hg hf ?_
    intro t ht
    obtain ⟨X, hx⟩ := (mg t ht).1
    apply le_of_mul_le_mul_left _ ht.1
    rw [← hx]
    exact (pull_test_le hk hρ hσ ht X).trans ((mf t ht).2 (Set.mem_range_self (pull K X)))
  · rw [top_iff.mpr hs]
    exact le_top

/-- **Quantum data processing for every finite-dimensional CPTP map.**
Both states may be singular. No invertibility or normalization of the
positive inputs is needed. -/
theorem data_processing (h : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (Φ ρ) (Φ σ) ≤ relativeEntropy ρ σ := by
  obtain ⟨K, hk, e⟩ := h.kraus
  rw [e ρ, e σ]
  exact kraus_data_processing hk hρ hσ

end
end Theory.QuantumChannels
