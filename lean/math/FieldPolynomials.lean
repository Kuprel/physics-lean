import Mathlib
import math.Irreducible

/-!
# Finite-particle vectors for a charged Bose field

Work on the full algebraic symmetric algebra, before any Hilbert completion.
Multiplication creates a particle. A derivation contracts each factor with
the incoming wave function. Its product rule gives the canonical commutator.
-/
namespace Theory.FieldPolynomials
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open SymmetricAlgebra

section General
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
abbrev Poly (V : Type*) [AddCommGroup V] [Module ℂ V] := SymmetricAlgebra ℂ V

/-- Extend the first variation of the generators to all polynomials in them. -/
private def jet (f : V →ₗ[ℂ] Poly V) :
    Poly V →ₐ[ℂ] TrivSqZeroExt (Poly V) (Poly V) :=
  SymmetricAlgebra.lift (M := V) {
    toFun := fun v => ⟨ι ℂ V v, f v⟩
    map_add' := by intros; rw [map_add, map_add]; rfl
    map_smul' := by intros; rw [map_smul, map_smul]; rfl }

private theorem jet_fst (f : V →ₗ[ℂ] Poly V) (p : Poly V) : (jet f p).fst = p := by
  have h : (TrivSqZeroExt.fstHom ℂ (Poly V) (Poly V)).comp (jet f) =
      AlgHom.id ℂ (Poly V) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    change (jet f (ι ℂ V v)).fst = ι ℂ V v
    unfold jet
    rw [lift_ι_apply]
    rfl
  exact DFunLike.congr_fun h p

def extend (f : V →ₗ[ℂ] Poly V) : Derivation ℂ (Poly V) (Poly V) :=
  Derivation.mk' (((TrivSqZeroExt.sndHom _ _).restrictScalars ℂ).comp (jet f).toLinearMap)
    (by
      intro a b
      change (jet f (a * b)).snd = a * (jet f b).snd + b * (jet f a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, jet_fst, jet_fst]
      change a * (jet f b).snd + (jet f a).snd * b = _
      rw [mul_comm _ b])

@[simp] theorem extend_generator (f : V →ₗ[ℂ] Poly V) (v : V) :
    extend f (ι ℂ V v) = f v := by
  change (jet f (ι ℂ V v)).snd = _
  unfold jet
  rw [lift_ι_apply]
  rfl

theorem bracket (D E F : Derivation ℂ (Poly V) (Poly V))
    (h : ∀ v, D (E (ι ℂ V v)) - E (D (ι ℂ V v)) = F (ι ℂ V v)) (p : Poly V) :
    D (E p) - E (D p) = F p := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap c => simp
  | ι v => exact h v
  | mul a b ha hb =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    rw [← ha, ← hb]
    ring
  | add a b ha hb => simp only [map_add]; rw [← ha, ← hb]; ring

end General

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def lower (u : V →ₗ[ℂ] ℂ) : Derivation ℂ (Poly V) (Poly V) :=
  extend ((Algebra.linearMap ℂ (Poly V)).comp u)

@[simp] theorem lower_generator (u : V →ₗ[ℂ] ℂ) (v : V) :
    lower u (ι ℂ V v) = algebraMap ℂ (Poly V) (u v) := by
  rw [lower, extend_generator]
  rfl

/-- The vacuum is 1. Its dual extracts the constant term. -/
def vacuum : Poly V →ₐ[ℂ] ℂ := SymmetricAlgebra.algebraMapInv

def field (u : V →ₗ[ℂ] ℂ) (v : V) : Module.End ℂ (Poly V) :=
  (lower u).toLinearMap + LinearMap.mulLeft ℂ (ι ℂ V v)

theorem apply_field (u : V →ₗ[ℂ] ℂ) (v : V) (p : Poly V) :
    field u v p = lower u p + ι ℂ V v * p := rfl

theorem two_point (u w : V →ₗ[ℂ] ℂ) (v y : V) :
    vacuum (field u v (field w y 1)) = u y := by
  simp [vacuum, apply_field, algebraMapInv_ι]

/-- The commutator is central on the entire polynomial domain. -/
theorem commutator (u w : V →ₗ[ℂ] ℂ) (v y : V) (p : Poly V) :
    field u v (field w y p) - field w y (field u v p) = (u y - w v) • p := by
  have h := bracket (lower u) (lower w) 0 (by intro z; simp) p
  simp only [Derivation.zero_apply, sub_eq_zero] at h
  simp only [apply_field, map_add, Derivation.leibniz, smul_eq_mul, lower_generator,
    Algebra.smul_def, map_sub]
  rw [h]
  ring

/-- Add the one-particle charges over all factors of a monomial. -/
def total (q : Module.End ℂ V) : Derivation ℂ (Poly V) (Poly V) :=
  extend ((ι ℂ V).comp q)

@[simp] theorem total_generator (q : Module.End ℂ V) (v : V) :
    total q (ι ℂ V v) = ι ℂ V (q v) := by
  rw [total, extend_generator, LinearMap.comp_apply]

theorem charge (q : Module.End ℂ V) (u : V →ₗ[ℂ] ℂ) (v : V) (c : ℂ)
    (hu : ∀ z, u (q z) = -c * u z) (hv : q v = c • v) (p : Poly V) :
    total q (field u v p) - field u v (total q p) = c • field u v p := by
  have h := bracket (total q) (lower u) (c • lower u) (by
    intro z
    simp [hu, Algebra.smul_def]) p
  simp only [Derivation.smul_apply] at h
  simp only [apply_field, map_add, Derivation.leibniz, smul_eq_mul, total_generator, hv,
    map_smul, Algebra.smul_def] at h ⊢
  linear_combination h

end
end Theory.FieldPolynomials
