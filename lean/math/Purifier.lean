import math.Entanglement
import math.CodeRecovery

/-!
# Schmidt vectors, equivalent purifications and ensemble measurements

An ensemble is a family of subnormalized kets. Their squared norms are the
outcome probabilities. Zero kets account for unused outcomes after padding.
-/
namespace Theory.Purifier
open Matrix Composite Universal
open scoped ComplexOrder
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def amplitudes (ψ : A × B → ℂ) : Matrix B A ℂ := of fun b a => ψ (a,b)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem reduced (ψ : A × B → ℂ) :
    (amplitudes ψ)ᴴ * amplitudes ψ = (ptraceB (ketbra ψ ψ))ᵀ := by
  ext i j
  simp [Matrix.mul_apply, amplitudes, ptraceB_apply, ketbra_apply, mul_comm]

/-- Add unused labels to both environments. Only the environment is rotated. -/
theorem equivalent (ψ : A × B → ℂ) (φ : A × C → ℂ)
    (h : ptraceB (ketbra ψ ψ) = ptraceB (ketbra φ φ)) :
    ∃ U : Matrix (B ⊕ C) (B ⊕ C) ℂ, Uᴴ * U = 1 ∧
      ∀ (x : B ⊕ C) (a : A), ∑ b, U x (.inl b) * ψ (a,b) =
        Sum.elim (fun _ => 0) (fun c => φ (a,c)) x := by
  let P : Matrix (B ⊕ C) A ℂ := of fun x => match x with
    | .inl b => amplitudes ψ b
    | .inr _ => fun _ => 0
  let Q : Matrix (B ⊕ C) A ℂ := of fun x => match x with
    | .inl _ => fun _ => 0
    | .inr c => amplitudes φ c
  have eq : Pᴴ * P = Qᴴ * Q := by
    ext i j
    simpa [P,Q,Matrix.mul_apply,Fintype.sum_sum_type] using
      congrArg (fun M : Matrix A A ℂ => M i j)
        ((reduced ψ).trans ((congrArg Matrix.transpose h).trans (reduced φ).symm))
  obtain ⟨U,hu,he⟩ := QuantumCode.gram eq
  refine ⟨U,hu,fun x a => ?_⟩
  have e := congrArg (fun M : Matrix (B ⊕ C) A ℂ => M x a) he
  cases x <;> simpa [P,Q,Matrix.mul_apply,Fintype.sum_sum_type,amplitudes] using e

/-- Measuring the rotated purifier in the label basis realizes the prescribed
ensemble. Every additional outcome has identically zero amplitude. -/
theorem ensemble (ψ : A × B → ℂ) (w : C → A → ℂ)
    (h : ptraceB (ketbra ψ ψ) = ∑ c, ketbra (w c) (w c)) :
    ∃ U : Matrix (B ⊕ C) (B ⊕ C) ℂ, Uᴴ * U = 1 ∧
      (∀ c a, ∑ b, U (.inr c) (.inl b) * ψ (a,b) = w c a) ∧
      (∀ i a, ∑ b, U (.inl i) (.inl b) * ψ (a,b) = 0) := by
  let φ : A × C → ℂ := fun x => w x.2 x.1
  have e : ptraceB (ketbra ψ ψ) = ptraceB (ketbra φ φ) := by
    rw [h]
    ext i j
    simp [ptraceB_apply,ketbra_apply,Matrix.sum_apply,φ]
  obtain ⟨U,hu,eq⟩ := equivalent ψ φ e
  exact ⟨U,hu,fun c => eq (.inr c),fun i => eq (.inl i)⟩

omit [DecidableEq B] in
/-- Zero Schmidt weights may be discarded. Both families are orthonormal on
the support, even when the second space is the smaller one. -/
theorem schmidt (ψ : A × B → ℂ) (hn : star ψ ⬝ᵥ ψ = 1) :
    ∃ (p : A → ℝ) (u : A → A → ℂ) (v : A → B → ℂ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i j, p i ≠ 0 → p j ≠ 0 → star (v i) ⬝ᵥ v j = if i = j then 1 else 0) ∧
      ∀ a b, ψ (a,b) = ∑ i, (Real.sqrt (p i) : ℂ) * u i a * v i b := by
  let X := amplitudes ψ
  have hp := posSemidef_conjTranspose_mul_self X
  let U := hp.isHermitian.eigenvectorUnitary
  let p := hp.isHermitian.eigenvalues
  let D := X * U.val
  have hu : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hu' : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
  have hd : Dᴴ * D = diagonal (fun i => (p i : ℂ)) := by
    unfold D
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U.valᴴ]
    have e := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at e
    exact e
  have total : ∑ i, p i = 1 := by
    have eq : trace (Dᴴ * D) = (1 : ℂ) := by
      unfold D
      rw [conjTranspose_mul, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc X,
        hu', Matrix.mul_one, trace_mul_comm]
      rw [show X = amplitudes ψ from rfl, reduced, trace_transpose,
        ptraceB_trace, ketbra_trace, hn]
    rw [hd, trace_diagonal] at eq
    exact_mod_cast eq
  let u := fun i a => star (U.val a i)
  let v := fun i b => D b i / (Real.sqrt (p i) : ℂ)
  have dp (i j : A) : ∑ b, star (D b i) * D b j = if i = j then (p i : ℂ) else 0 := by
    simpa [Matrix.mul_apply, diagonal_apply] using congrArg (fun M : Matrix A A ℂ => M i j) hd
  have nz (i : A) (hi : p i ≠ 0) : (Real.sqrt (p i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (lt_of_le_of_ne (hp.eigenvalues_nonneg i) hi.symm)).ne'
  refine ⟨p,u,v,hp.eigenvalues_nonneg,total,?_,?_,?_⟩
  · intro i j
    simpa [dotProduct, u, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using
      congrArg (fun M : Matrix A A ℂ => M j i) hu
  · intro i j hi hj
    simp only [dotProduct, v, Pi.star_apply, star_div₀, Complex.star_def,
      Complex.conj_ofReal,div_mul_div_comm,← Finset.sum_div]
    rw [show ∑ b, (starRingEnd ℂ) (D b i) * D b j = _ from dp i j]
    split
    · subst j
      rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hp.eigenvalues_nonneg i)]
      exact div_self (Complex.ofReal_ne_zero.mpr hi)
    · exact zero_div _
  · intro a b
    have eq : D * U.valᴴ = X := by rw [show D = X * U.val from rfl, Matrix.mul_assoc,hu',Matrix.mul_one]
    change X b a = _
    rw [← eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [conjTranspose_apply, u, v]
    by_cases hi : p i = 0
    · have z : (fun b => D b i) = 0 := dotProduct_star_self_eq_zero.mp
        (by simpa [dotProduct, hi] using dp i i)
      have zi : D b i = 0 := congrFun z b
      simp [zi]
    · have ne := nz i hi
      field_simp

end
end Theory.Purifier
