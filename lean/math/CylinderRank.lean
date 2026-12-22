import math.CylinderPacking
import math.ScalarRank

/-!
# Finite-rank cylinder correlators to every order

The leading term uses only the dimension-two AdS packets. The remaining
coefficients use the dimension-one propagators and the colour-line count.
These are matrix elements of the free quadratic singlet preparations.
-/
namespace Theory.Cylinder.Packing
noncomputable section
set_option autoImplicit false
open SingletLoops ScalarPacking BosonPermanent Filter Topology
open Singlet (Point)
open scoped InnerProductSpace ComplexConjugate

variable {k : ℕ} (p q : Fin k → Point)

def correlation (N : ℕ) : ℂ := ⟪boundary N ⟨k,p⟩,boundary N ⟨k,q⟩⟫_ℂ

def answer := correctionCoeff Singlet.field p q

theorem finite (N : ℕ) :
    correlation p q N =
      (2:ℂ)⁻¹ ^ k * gram (twice Singlet.field p) (twice Singlet.field q) N :=
  ScalarPacking.finite p q (x := Singlet.field) (N^2-1)

theorem leading_scalar :
    answer p q 0 = ⟪sym (Singlet.scalar ∘ p),sym (Singlet.scalar ∘ q)⟫_ℂ :=
  ScalarPacking.adS_scalar p q Singlet.square

theorem expansion (h : ℕ) :
    Tendsto (fun N : ℕ => (N:ℂ)^(2*h) * (correlation p q N -
      ∑ j ∈ Finset.range (h+1), answer p q j / (N:ℂ)^(2*j))) atTop (𝓝 0) :=
  ScalarPacking.expansion p q Singlet.field h

theorem leading_correction :
    Tendsto (fun N : ℕ => (N:ℂ)^2 * (correlation p q N -
      ⟪sym (Singlet.scalar ∘ p),sym (Singlet.scalar ∘ q)⟫_ℂ)) atTop (𝓝 (answer p q 1)) :=
  ScalarPacking.leading_correction p q Singlet.square

theorem first_diagrams :
    answer p q 1 = (2:ℂ)⁻¹ ^ k *
      ∑ u : Wick k, if deficit u = 1 then
        (∏ i, ⟪Singlet.field (p i.1),Singlet.field (q (u i).1)⟫_ℂ) else 0 := by
  rw [answer,correctionCoeff,one_line]
  rfl

end
end Theory.Cylinder.Packing
