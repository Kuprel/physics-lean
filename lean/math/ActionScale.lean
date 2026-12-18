import math.CoupledAction
import math.GravityActionLinks
import math.PlanckResponse

/-!
# From the coupled action to the low-energy expansion

Extract the leading response from the cosine coefficient of the actual
source in the metric variation, including electromagnetic stress. Bound
the summed correction in the linear response model under the explicit
Planck norm hypothesis. Separately, count the momentum powers in a
connected four-dimensional diagram with two-derivative propagators.
The latter calculation concerns homogeneous scaling before integration.
-/
namespace Theory.ActionScale
open Matrix Curvature FirstOrderAction PalatiniVariation MassiveResponse
open CoupledAction PlanckResponse Scales
noncomputable section

variable (k : Vec) (H : Tensor) (s : FirstOrder) (κ : ℝ) (F T : Mat 4 FirstOrder)

def coupled :=
  ∀ B : Mat 4 FirstOrder, Bᵀ = B → ∃ P : Conn 4 FirstOrder,
    first (waveD k) (waveConnection k H) P (waveMetric H) (waveInverse H) s B 0 κ T +
      (2*κ) • metricEM (waveMetric H) (waveInverse H) s B F =
      boundary (waveD k) P (s • waveInverse H)

def drive : Tensor := fun i j =>
  2 * ((κ • (T + Maxwell.stress (waveMetric H) (waveInverse H) F)) i j).snd.1

theorem symbol (hH : ∀ i j, H i j = H j i) (hs : IsUnit s)
    (hv : Volume (waveD k) (waveConnection k H) s) (hT : Tᵀ = T)
    (stat : coupled k H s κ F T) : drive H κ F T = gravity k H := by
  have hw := firstOrder_weakWave k H hH
  have hsym := Maxwell.stress_symm _ _ hw.metric_symm hw.inverse F
  have ht := (GravityActionLinks.weak_iff k H hH s hs hv κ
    (T + Maxwell.stress (waveMetric H) (waveInverse H) F)
    (by rw [transpose_add,hT,hsym])).mp (by
      intro B hb
      obtain ⟨P,hp⟩ := stat B hb
      rw [combine] at hp
      exact ⟨P,hp⟩)
  funext i j
  rw [drive,← ht i j]
  change _ = Forces.candidate 1 (-1) 1 (-1) 1 k H i j
  simp [cosWave]

theorem correction_bound (E : ℝ) (K : Tensor →L[ℝ] Tensor) (Y : Tensor)
    (hH : ∀ i j, H i j = H j i) (hs : IsUnit s)
    (hv : Volume (waveD (E • k)) (waveConnection (E • k) H) s) (hT : Tᵀ = T)
    (stat : coupled (E • k) H s κ F T)
    (response : Y = drive H κ F T + E^2 • K Y)
    {P δ : ℝ} (hp : 0 < P) (hk : ‖K‖ ≤ 1 / P)
    (he : E^2 < P) (err : E^2 / P ≤ δ * (1 - E^2 / P)) :
    ‖Y - E^2 • gravity k H‖ ≤ δ * ‖E^2 • gravity k H‖ := by
  rw [symbol (E • k) H s κ F T hH hs hv hT stat] at response
  exact gravity_error K k H Y response hp hk he err

open Finset
variable {V : Type} [Fintype V]

/-- The connected graph identity is loops + vertices = internal lines + 1.
Every loop measure contributes four powers of momentum, every internal
propagator removes two, and each vertex contributes its derivative count. -/
theorem power_count (L I : ℕ) (conn : L + Fintype.card V = I + 1)
    (d : V → ℕ) (hd : ∀ v, 2 ≤ d v) :
    4*L + ∑ v, d v = 2*I + (2 + 2*L + ∑ v, (d v - 2)) := by
  have h : (∑ v, d v) = 2 * Fintype.card V + ∑ v, (d v - 2) := by
    calc
      _ = ∑ v, (2 + (d v - 2)) := sum_congr rfl (fun v _ => (Nat.add_sub_of_le (hd v)).symm)
      _ = _ := by simp [sum_add_distrib,mul_comm]
  omega

theorem scaling {E : ℝ} (he : E ≠ 0) (L I : ℕ) (conn : L + Fintype.card V = I + 1)
    (d : V → ℕ) (hd : ∀ v, 2 ≤ d v) :
    (E^4)^L * (∏ v, E^(d v)) / (E^2)^I = E^(2 + 2*L + ∑ v, (d v - 2)) := by
  rw [← pow_mul,prod_pow_eq_pow_sum,← pow_add,power_count L I conn d hd,pow_add,← pow_mul,
    mul_div_cancel_left₀ _ (pow_ne_zero _ he)]

section CurvatureTerms
variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (Γ : Conn 4 A) (g gi : Mat 4 A)

def change (R : Mat 4 A) (x y : A) :=
  x • (gi * R * gi) + ((-y - (1/2 : ℝ) • x) * pair gi R) • gi

/-- Four-dimensional trace reversal. The two coefficients of Ricci²
and R² are arbitrary. No restriction is imposed on the Weyl tensor. -/
theorem redefinition (hg : gᵀ = g) (hi : g * gi = 1) (x y : A) :
    let R := ricci δ Γ
    pair (change gi R x y) (einstein δ Γ g gi) =
      x * pair (gi * R * gi) R + y * (Curvature.scalar δ Γ gi)^2 := by
  intro R
  have h₁ : pair gi g = (4 : A) := by
    rw [FirstOrderAction.pair_comm,pair,sum_inverse_eq_trace g hg,hi,trace_one]
    simp
  have h₂ : pair (gi * R * gi) g = pair gi R := by
    rw [FirstOrderAction.pair_comm,pair,sum_inverse_eq_trace g hg,← Matrix.mul_assoc,← Matrix.mul_assoc,
      hi,one_mul,pair,sum_inverse_eq_trace gi (inverse_symm g gi hg hi),trace_mul_comm]
  have hh : 2 * algebraMap ℝ A (1/2) = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℝ A)
      (show (2:ℝ) * (1/2) = 1 by norm_num)
  change pair (change gi R x y) (R - ((1/2:ℝ) • pair gi R) • g) = _ + y * (pair gi R)^2
  rw [pair_sub,FirstOrderAction.pair_comm _ (_ • g),pair_smul,FirstOrderAction.pair_comm g]
  simp only [change,add_pair,pair_smul,h₁,h₂]
  simp only [Algebra.smul_def]
  linear_combination ((pair gi R)^2 * (2*x * algebraMap ℝ A (1/2) + 2*y)) * hh

/-- Infinitesimal field redefinition in the gravitational action at
zero cosmological constant. The connection term is an explicit divergence. -/
theorem curvature_terms (P : Conn 4 A) (v : A) (hg : gᵀ = g) (hi : g * gi = 1)
    (ht : TorsionFree Γ) (hc : Compatible δ Γ g) (hv : Volume δ Γ v) (x y : A) :
    let R := ricci δ Γ
    first δ Γ P g gi v (change gi R x y) 0 1 0 =
      boundary δ P (v • gi) + v *
        (x * pair (gi * R * gi) R + y * (Curvature.scalar δ Γ gi)^2) := by
  intro R
  rw [bulk_boundary δ Γ P g gi v hi ht hc hv,zero_smul,add_zero,smul_zero,sub_zero,
    redefinition δ Γ g gi hg hi]

end CurvatureTerms
end
end Theory.ActionScale
