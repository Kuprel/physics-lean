import math.SpecialIrrep

/-!
# The normalized real trace of SU(n)

The primitive central phase is nontrivial for n ≥ 2. Its square is
nontrivial for n ≥ 3. Only the second-moment formula needs the latter.
-/
namespace Theory.SpecialColour
noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory Wilson

variable {n : ℕ}

def phase (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)

theorem primitive (a : 0 < n) : IsPrimitiveRoot (phase n) n :=
  Complex.isPrimitiveRoot_exp n a.ne'

theorem modulus (a : 0 < n) : ‖phase n‖ = 1 := (primitive a).norm'_eq_one a.ne'

theorem charged (a : 2 ≤ n) : (phase n).re ≠ 1 := by
  intro h
  apply (primitive (by omega : 0 < n)).ne_one a
  have e := Complex.normSq_eq_norm_sq (phase n)
  rw [Complex.normSq_apply,h,modulus (by omega)] at e
  exact Complex.ext h (by rw [Complex.one_im]; nlinarith only [e])

def central (a : 0 < n) : SU n :=
  ⟨phase n • (1 : Mat n), mem_specialUnitaryGroup_iff.mpr (by
    constructor
    · rw [Matrix.smul_eq_diagonal_mul,mul_one]
      exact diagonal_unitary _ (fun _ => modulus a)
    rw [Matrix.det_smul,Fintype.card_fin,(primitive a).pow_eq_one,det_one,one_mul])⟩

def colour (a : 2 ≤ n) : Colour (SU n) (Fin n) where
  ρ := standard n
  cont := continuous_subtype_val
  unitary _ := rfl
  irreducible M c := irreducible M c (by omega)
  z := central (by omega : 0 < n)
  central g := by
    apply Subtype.ext
    change (phase n • (1:Mat n)) * g.val = g.val * (phase n • (1:Mat n))
    rw [Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul]
  phase := phase n
  charged := charged a
  twist g := by
    change (phase n • (1:Mat n)) * g.val = phase n • g.val
    rw [Matrix.smul_mul,one_mul]

theorem nonreal (a : 3 ≤ n) :
    (colour (by omega : 2 ≤ n)).phase ^ 2 ≠ 1 :=
  (primitive (by omega : 0 < n)).pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) a

theorem realTrace (a : 2 ≤ n) (g : SU n) :
    (colour a).χ g = g.val.trace.re / n := by
  change g.val.trace.re / Fintype.card (Fin n) = _
  rw [Fintype.card_fin]

theorem variance (a : 3 ≤ n) :
    (∫ g : SU n, (g.val.trace.re / n)^2 ∂haar n) = 1 / (2*(n:ℝ)^2) := by
  let _ : NeZero n := ⟨by omega⟩
  have v := HaarGraph.coefficient (haar n) (colour (by omega : 2 ≤ n)) (nonreal a)
  simpa only [Colour.coeff,realTrace,Fintype.card_fin,pow_two] using v

theorem genus_one (a : 2 ≤ n) :
    (∫ v, ∫ u, (HaarGraph.handle u v).val.trace.re / n ∂haar n ∂haar n) =
      1 / (n:ℝ)^2 := by
  let _ : NeZero n := ⟨by omega⟩
  have v := HaarGraph.handle_character (haar n) (colour a) 1
  rw [Colour.χ_one] at v
  simpa only [one_mul,realTrace,Fintype.card_fin] using v

end
end Theory.SpecialColour
