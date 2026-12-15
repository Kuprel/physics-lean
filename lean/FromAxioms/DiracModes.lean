import FromAxioms.QEDGauge
import FromAxioms.QEDScattering

/-!
# Acting on Fourier modes with the minimally coupled Dirac operator

Use exp(i p·x). Multiplication by one potential wave shifts p to p+q.
The term linear in that wave is determined by the covariant derivative.
The factor i is removed from the whole equation in momentum space.
-/

namespace FromAxioms.DiracModes
noncomputable section
open Matrix QEDScattering
open Soft (slash gam)
open Complex (I)
variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (δ : Fin 4 → Derivation ℝ A A) (ι : ℂ →+* A)

def mode (u : Spinor) (f : A) : QEDGauge.Spinor A := fun i => ι (u i) * f
def potential (a : Four) (h : A) : Fin 4 → A := fun μ => ι (a μ) * h

theorem slash_apply (a : Four) (u : Spinor) (i : Fin 4) :
    (slash gam a *ᵥ u) i = ∑ μ, (a μ : ℂ) * (gam μ *ᵥ u) i := by
  unfold slash
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [QED.real_smul_matrix, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

theorem on_mode (hι : ∀ μ z, δ μ (ι z) = 0)
    (e m : ℝ) (p a : Four) (u : Spinor) (f h : A)
    (hf : ∀ μ, δ μ f = ι (I * p μ) * f) :
    QEDGauge.dirac δ ι (ι (I * e)) (potential ι a h) (mode ι u f) + ι m • mode ι u f =
      ι I • (mode ι (dirac m p *ᵥ u) f -
        ι e • mode ι (slash gam a *ᵥ u) (h * f)) := by
  have hd (μ : Fin 4) (i : Fin 4) :
      (QEDGauge.gamma ι μ *ᵥ
        QEDGauge.D δ (ι (I * e)) (potential ι a h) μ (mode ι u f)) i =
      ι I * (ι (p μ) * ι ((gam μ *ᵥ u) i) * f -
        ι e * (ι (a μ) * ι ((gam μ *ᵥ u) i) * (h * f))) := by
    simp only [mulVec, dotProduct, QEDGauge.D, QEDGauge.cov, potential, mode,
      QEDGauge.gamma, Matrix.map_apply, Derivation.leibniz, hι, hf, smul_eq_mul, map_mul,
      map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  funext i
  have hI : ι I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [QEDGauge.dirac, Pi.add_apply, Finset.sum_apply, hd]
  simp only [Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, mode, dirac, sub_mulVec, smul_mulVec, one_mulVec, slash_apply, map_sub,
    map_mul, map_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  linear_combination (ι m * ι (u i) * f) * hI


/-- Fourier phases add their momenta. -/
def phase (p x : Four) := Complex.exp (I * ((p ⬝ᵥ x : ℝ) : ℂ))
theorem add_phase (q p x : Four) : phase q x * phase p x = phase (q+p) x := by
  simp only [phase, add_dotProduct, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- First order in a mode of the potential, with charge stripped.
A difference of free symbols is exact because the Dirac symbol is affine. -/
def insertion (m : ℝ) (p a : Four) := dirac m p - dirac m (p - a)

theorem vertex (m : ℝ) (p a : Four) : insertion m p a = slash gam a := by
  rw [insertion, dirac, dirac, QED.slash_sub]
  abel

theorem charge_vertex (m e : ℝ) (p a : Four) : insertion m p (e • a) = e • slash gam a := by
  rw [vertex, slash, slash, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- The inverse used between insertions is unique wherever the spinor
symbol is invertible. No choice of pole prescription is needed there. -/
theorem free_inverse (m : ℝ) (r : Four) (hr : Soft.dot r r + m^2 ≠ 0) :
    (dirac m r)⁻¹ = electron m r :=
  Matrix.inv_eq_right_inv (electron_inverse m r hr).1

end
end FromAxioms.DiracModes
