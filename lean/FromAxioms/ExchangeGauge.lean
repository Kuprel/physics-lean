import FromAxioms.ExchangeRadiation

/-!
# Gauge cancellation for spin two in scalar exchange

A polarization shift in the graviton amplitude is a longitudinal
photon insertion weighted by a linear function of the momentum. Momentum
conservation at the two cubic interactions cancels these insertions
when every scalar couples to gravity with the same strength.
-/
namespace FromAxioms.ScalarExchange.Model
noncomputable section
open Forces HigherSpin QEDScattering TreePoles Emission

variable (D : Model) {F F' : Vertex} {t : ℝ}

/-- The difference of the two vertices, evaluated on any line. -/
def Change (F F' : Vertex) (B : Four → ℂ) :=
  ∀ (g m : ℝ) (p : Four) (s t : ℝ), let r := p + (s*t) • D.q
    F' g m p r = F g m p r + B p * Emission.photon D.Q g m p r

def Balanced (B : Four → ℂ) :=
  D.charge 0 * B (D.p 0) - D.charge 2 * B (D.p 2) = D.G * B D.K ∧
  D.charge 3 * B (D.p 3) - D.charge 1 * B (D.p 1) = D.G * B D.K

variable {B : Four → ℂ}

theorem cancel (h : D.Channel) (hc : D.Balanced B) (hv : D.Change F F' B)
    (ht : t ≠ 0) (hd : D.denom (-1) t ≠ 0) :
    D.radiation F' t = D.radiation F t := by
  have he (i : Leg) :
      D.numerator F' i t / D.external i t = D.numerator F i t / D.external i t +
        B (D.p i) * (D.weights i * (D.left * D.right / D.denom (side i) t) / t) := by
    rw [← D.longitudinal h i ht]
    simp only [numerator, legVertex, hv _ _ _ _ _]
    ring
  have hi : D.internal F' t = D.internal F t +
      B D.K * (D.G * (D.left * D.right / D.denom (-1) t - D.left * D.right / D.denom 0 0) / t) := by
    rw [← D.contact h ht hd]
    simp only [internal, middleVertex, hv _ _ _ _ _]
    ring
  rw [attachments, attachments, tree, tree]
  change D.internal F' t + (∑ i, D.numerator F' i t / D.external i t) =
    D.internal F t + (∑ i, D.numerator F i t / D.external i t)
  simp only [hi, he, Finset.sum_add_distrib, Fin.sum_univ_four]
  simp [weights, side, sign, D.denom_fixed, Forces.vec4_2, Forces.vec4_3]
  linear_combination -(D.left * D.right / D.denom (-1) t / t) * hc.1 +
    (D.left * D.right / D.denom 0 0 / t) * hc.2

def Universal := ∀ i, D.charge i = D.G

def weight (q e : V) (c : ℂ) : Four →ₗ[ℝ] ℂ :=
  (2 * c) • pair e + c^2 • pair q

theorem balanced (h : D.Channel) (hu : D.Universal) (L : Four →ₗ[ℝ] ℂ) :
    D.Balanced L := by
  have hk : D.p 3 - D.p 1 = D.K := by
    unfold K
    linear_combination (norm := abel) -h.balance
  unfold Universal at hu
  simp only [Balanced, hu, ← mul_sub, ← map_sub, hk, K, and_self]


theorem shifted_null (h : D.Channel) {e : V} (he : mink D.Q e = 0) (hn : mink e e = 0) (c : ℂ) :
    mink D.Q (e + c • D.Q) = 0 ∧ mink (e + c • D.Q) (e + c • D.Q) = 0 := by
  have hq := (D.kinematics h).null
  constructor
  · rw [mink_add_smul, he, hq]; ring
  · simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he hn hq ⊢
    linear_combination hn + 2*c * he + c^2 * hq

theorem graviton_gauge (h : D.Channel) (hu : D.Universal) {e : V} (he : mink D.Q e = 0)
    (hn : mink e e = 0) (ht : t ≠ 0) (hd : D.denom (-1) t ≠ 0) (c : ℂ) :
    D.radiation (Emission.gravity (e + c • D.Q)) t = D.radiation (Emission.gravity e) t := by
  obtain ⟨he',hn'⟩ := D.shifted_null h he hn c
  refine D.cancel h (D.balanced h hu (weight D.Q e c)) ?_ ht hd
  intro g m p s τ
  dsimp only
  rw [metric_rule he' hn', metric_rule he hn, vector_rule (D.kinematics h).null,
    mink_add_smul]
  simp only [weight, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  change _ = _ + (2*c * mink (vec p) e + c^2 * mink (vec p) D.Q) * _
  ring

end
end FromAxioms.ScalarExchange.Model
