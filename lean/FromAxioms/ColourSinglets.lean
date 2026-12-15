import FromAxioms.Charges

/-!
# Colour singlets and quark charges

A quark and an antiquark form an endomorphism of colour space.
A three-quark tensor is evaluated on three dual probes, one per row
of a matrix. Under a colour rotation each probe acts on the rotated
vector. The resulting right multiplication explains the determinant.
-/
namespace FromAxioms.ColourSinglets

open Matrix Charges
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev Colour := specialUnitaryGroup (Fin 3) ℂ

def pair (U : Colour) (A : Mat) : Mat := U.val * A * U.valᴴ

theorem meson : (1 : Mat) ≠ 0 ∧ ∀ U, pair U 1 = 1 := by
  refine ⟨one_ne_zero, fun U => ?_⟩
  rw [pair, mul_one, ← Matrix.star_eq_conjTranspose]
  exact U.property.1.2

def rotate (U : Colour) (ψ : Mat → ℂ) (P : Mat) := ψ (P * U.val)

theorem representation (U V : Colour) (ψ : Mat → ℂ) :
    rotate U (rotate V ψ) = rotate (U * V) ψ := by
  ext P
  simp [rotate, Matrix.mul_assoc]

def singlet (P : Mat) : ℂ := P.det

theorem baryon : singlet ≠ 0 ∧ ∀ U, rotate U singlet = singlet := by
  constructor
  · intro h
    have h1 := congrFun h 1
    simp [singlet] at h1
  intro U
  funext P
  have hU : U.val.det = 1 := U.property.2
  simp [rotate, singlet, Matrix.det_mul, hU]

theorem alternating (P : Mat) (σ : Equiv.Perm (Fin 3)) :
    singlet (P.submatrix σ id) = (Equiv.Perm.sign σ : ℤ) * singlet P := by
  simp [singlet, det_permute]

inductive Flavour | u | d deriving DecidableEq

open Flavour

abbrev Word := Fin 3 → Flavour

def electric (qu : ℝ) : Flavour → ℝ
  | u => qu
  | d => down qu

/-- Insert the single-quark generator into one tensor slot. -/
def leg (qu : ℝ) (f : Word) (i : Fin 3) : (Mat → ℂ) →ₗ[ℂ] (Mat → ℂ) where
  toFun ψ P := ψ (P.updateRow i ((electric qu (f i) : ℂ) • P i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def total (qu : ℝ) (f : Word) := ∑ i, leg qu f i

theorem leg_eigen (qu : ℝ) (f : Word) (i : Fin 3) :
    leg qu f i singlet = (electric qu (f i) : ℂ) • singlet := by
  funext P
  change (P.updateRow i ((electric qu (f i) : ℂ) • P i)).det = (electric qu (f i) : ℂ) * P.det
  rw [det_updateRow_smul, updateRow_eq_self]

theorem eigen (qu : ℝ) (f : Word) :
    total qu f singlet = ((∑ i, electric qu (f i) : ℝ) : ℂ) • singlet := by
  simp only [total, LinearMap.sum_apply, leg_eigen, ← Finset.sum_smul, Complex.ofReal_sum]

theorem nucleons (qu : ℝ) :
    total qu ![u,u,d] singlet = (proton qu : ℂ) • singlet ∧
    total qu ![u,d,d] singlet = (neutron qu : ℂ) • singlet := by
  rw [eigen, eigen]
  simp [Fin.sum_univ_three, electric, proton, neutron, two_mul, add_assoc]

theorem observed {qu qe : ℝ} (h : Consistent (family qu qe)) :
    total qu ![u,u,d] singlet = singlet ∧ total qu ![u,d,d] singlet = 0 := by
  rw [(nucleons qu).1, (nucleons qu).2, ((charges_forced qu qe).1 h).1]
  norm_num [proton, neutron, down]

end
end FromAxioms.ColourSinglets
