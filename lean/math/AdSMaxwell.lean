import math.AdSInducedMetric
import math.AntiDeSitter
import math.Maxwell

/-!
# Maxwell sources and stress in the induced Poincaré metric
-/
namespace Theory.PoincareAdS
noncomputable section
open Theory.Curvature Theory.AntiDeSitter Theory.Maxwell
open Matrix hiding scalar
open Real

variable {n : ℕ} {L : ℝ}

/-- Logarithmic depth, time, then the spatial coordinates along the boundary. -/
def coords (r : ℝ) (q : Boundary n) : Fin (n+2) → ℝ :=
  Fin.cons r (Fin.cons q.1 q.2)

def evaluateMetric (g : Matrix (Fin n) (Fin n) (SmoothFn n)) (p v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (g i j).val p * v i * v j

/-- Evaluation of the smooth tensor used by the curvature code equals the
pullback of the ambient quadratic form on every coordinate tangent. -/
theorem pullback (hL : 0 < L) (r u : ℝ) (q v : Boundary n) :
    evaluateMetric (ads (n+1) L) (coords r q) (coords u v) =
      quad (velocity L (exp (-r)) (-(exp (-r)*u)) q v) := by
  rw [logarithmic hL]
  have key (P : Prop) [Decidable P] (x : SmoothFn (n+2)) (p : Fin (n+2) → ℝ) :
      (if P then x else 0 : SmoothFn (n+2)).val p = if P then x.val p else 0 := by
    split <;> simp
  simp [evaluateMetric,ads,metric,radial,minkowski,coords,Fin.sum_univ_succ,
    Matrix.diagonal_apply,Matrix.smul_apply,expCoord,Ne.symm (Fin.succ_ne_zero _),key,mul_ite,ite_mul,eta,squares]
  simp_rw [mul_assoc, ← sq]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

section Laws

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin n → Derivation ℝ A A) (g gi : Matrix (Fin n) (Fin n) A)

def Balance (F : Matrix (Fin n) (Fin n) A) (J : Fin n → A) : Prop :=
  covDiv δ (leviCivita δ g gi) gi J = 0 ∧
    ∀ b, divergence δ (leviCivita δ g gi) gi (stress g gi F) b =
      ∑ c, ∑ e, J c * gi c e * F b e

theorem balance (hc : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1)
    (F : Matrix (Fin n) (Fin n) A) (J : Fin n → A) (hF : Fᵀ = -F)
    (hcl : ∀ a b c, δ a (F b c) + δ b (F c a) + δ c (F a b) = 0)
    (hJ : ∀ b, current δ (leviCivita δ g gi) gi F b = J b) :
    Balance δ g gi F J := by
  have ht := leviCivita_torsion_free δ g gi hg
  have he := leviCivita_compatible δ g gi hg hi
  refine ⟨source_must_be_conserved δ _ g gi hc ht hg hi he F hF J hJ, ?_⟩
  intro b
  rw [← funext hJ]
  exact stress_divergence_of_closed δ _ g gi ht hg hi he F hF hcl b

theorem balance_of_potential (hc : Commuting δ) (hg : gᵀ = g) (hi : g * gi = 1)
    (P J : Fin n → A)
    (hJ : ∀ b, current δ (leviCivita δ g gi) gi (fieldStrength δ P) b = J b) :
    Balance δ g gi (fieldStrength δ P) J :=
  balance δ g gi hc hg hi _ _ (fieldStrength_antisymm δ P) (homogeneous_maxwell δ hc P) hJ

end Laws

variable {d : ℕ}

theorem ads_symmetric (d : ℕ) (L : ℝ) : (ads d L)ᵀ = ads d L :=
  metric_symm _ (smooth_warp d).symm L

/-- The two Maxwell equations imply both balance laws with no
assumption of conservation, gauge choice or boundary condition. -/
theorem maxwell (hL : 0 < L) (F : Matrix (Fin (d+1)) (Fin (d+1)) (SmoothFn (d+1)))
    (J : Fin (d+1) → SmoothFn (d+1)) (hF : Fᵀ = -F)
    (hcl : ∀ a b c, smoothD (d+1) a (F b c) + smoothD (d+1) b (F c a) +
      smoothD (d+1) c (F a b) = 0)
    (hJ : ∀ b, current (smoothD (d+1))
      (leviCivita (smoothD (d+1)) (ads d L) (adsInv d L)) (adsInv d L) F b = J b) :
    Balance (smoothD (d+1)) (ads d L) (adsInv d L) F J :=
  balance _ _ _ (smoothD_commuting (d+1)) (ads_symmetric d L) (smooth_inverse d hL.ne')
    F J hF hcl hJ

/-- A smooth potential supplies antisymmetry and closure automatically. -/
theorem potential_balance (hL : 0 < L) (P J : Fin (d+1) → SmoothFn (d+1))
    (hJ : ∀ b, current (smoothD (d+1))
      (leviCivita (smoothD (d+1)) (ads d L) (adsInv d L)) (adsInv d L)
      (fieldStrength (smoothD (d+1)) P) b = J b) :
    Balance (smoothD (d+1)) (ads d L) (adsInv d L) (fieldStrength (smoothD (d+1)) P) J :=
  balance_of_potential _ _ _ (smoothD_commuting (d+1)) (ads_symmetric d L)
    (smooth_inverse d hL.ne') P J hJ

end
end Theory.PoincareAdS
