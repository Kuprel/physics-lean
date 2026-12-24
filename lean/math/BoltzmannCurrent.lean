import math.BoltzmannCollision

/-!
# Divergence of the relativistic Boltzmann entropy current

Use an inertial coordinate system and an arbitrary measure on momentum
labels, including continuous mass-shell measures. In units with k_B = 1
the entropy per cell is f(1-log f). Positivity, local differentiation
under the integral and integrability of the collision test are explicit.
-/
namespace Theory.BoltzmannCurrent
noncomputable section
open MeasureTheory Real Filter Topology BoltzmannCollision

variable {P : Type*} [MeasurableSpace P]

def entropy (z : ℝ) := z * (1 - log z)

theorem chain {f : ℝ → ℝ} {t y : ℝ} (hd : HasDerivAt f y t) (hp : 0 < f t) :
    HasDerivAt (fun s => entropy (f s)) (-log (f t) * y) t := by
  have he : -log (f t) * y = y * (1 - log (f t)) + f t * -(y / f t) := by
    rw [mul_neg, mul_div_cancel₀ _ hp.ne']
    ring
  rw [he]
  exact hd.fun_mul ((hd.log hp.ne').const_sub 1)

def moment (μ : Measure P) (w : P → ℝ) (f : P → ℝ) :=
  ∫ q, w q * entropy (f q) ∂μ

def integrand (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) (q : P) :=
  w q * (-log (F t q) * deriv (fun s => F s q) t)

/-- Local domination is on individual cells, before taking a moment. -/
structure Regular (μ : Measure P) (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) : Prop where
  measurable : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun q => w q * entropy (F s q)) μ
  finite : Integrable (fun q => w q * entropy (F t q)) μ
  slope : AEStronglyMeasurable (integrand w F t) μ
  local_bound : ∃ s ∈ 𝓝 t, ∃ b : P → ℝ, Integrable b μ ∧
    ∀ᵐ q ∂μ, ∀ r ∈ s, 0 < F r q ∧ DifferentiableAt ℝ (fun x => F x q) r ∧
      |integrand w F r q| ≤ b q

theorem Regular.differentiate {μ : Measure P} {w : P → ℝ} {F : ℝ → P → ℝ} {t : ℝ}
    (h : Regular μ w F t) :
    Integrable (integrand w F t) μ ∧
    HasDerivAt (fun s => moment μ w (F s)) (∫ q, integrand w F t q ∂μ) t := by
  obtain ⟨s, hs, b, hb, hq⟩ := h.local_bound
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r q => w q * entropy (F r q)) (F' := integrand w F) hs
    h.measurable h.finite h.slope ?_ hb ?_
  · filter_upwards [hq] with q hq'
    intro r hr
    rw [Real.norm_eq_abs]
    exact (hq' r hr).2.2
  · filter_upwards [hq] with q hq'
    intro r hr
    exact (chain (hq' r hr).2.1.hasDerivAt (hq' r hr).1).const_mul (w q)

def line (f : Four → P → ℝ) (x : Four) (i : Fin 4) (t : ℝ) :=
  f (x + t • Pi.single i 1)

def streaming (p : P → Four) (f : Four → P → ℝ) (x : Four) (q : P) :=
  ∑ i, p q i * deriv (fun t => line f x i t q) 0

def current (μ : Measure P) (p : P → Four) (f : Four → P → ℝ) (x : Four) (i : Fin 4) :=
  moment μ (fun q => p q i) (f x)

def divergence (J : Four → Four) (x : Four) :=
  ∑ i, deriv (fun t : ℝ => J (x + t • Pi.single i 1) i) 0

/-- The local kinetic equation, tested against one observable. -/
def tested (μ : Measure P) (ν : Measure (Channel P)) (p : P → Four)
    (f : Four → P → ℝ) (x : Four) (φ : P → ℝ) : Prop :=
  Integrable (fun q => φ q * streaming p f x q) μ →
    Integrable (transfer (f x) φ) ν →
    (∫ q, φ q * streaming p f x q ∂μ) = collision ν (f x) φ

/-- The local kinetic equation, tested against any admissible observable. -/
def equation (μ : Measure P) (ν : Measure (Channel P)) (p : P → Four)
    (f : Four → P → ℝ) (x : Four) : Prop :=
  ∀ φ : P → ℝ, tested μ ν p f x φ

variable {μ : Measure P} {ν : Measure (Channel P)} {p : P → Four}
  {f : Four → P → ℝ} {x : Four}

theorem balance (hf : ∀ q, 0 < f x q)
    (hr : ∀ i, Regular μ (fun q => p q i) (line f x i) 0)
    (hn : Integrable (production (f x)) ν)
    (he : tested μ ν p f x (fun q => -log (f x q))) :
    divergence (current μ p f) x = ∫ a, production (f x) a ∂ν := by
  let D := fun i => integrand (fun q => p q i) (line f x i) 0
  have hi (i : Fin 4) (_ : i ∈ Finset.univ) : Integrable (D i) μ :=
    (hr i).differentiate.1
  have hs : (fun q => -log (f x q) * streaming p f x q) = fun q => ∑ i, D i q := by
    funext q
    rw [streaming, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h₀ : line f x i 0 q = f x q := by simp [line]
    dsimp only [D, integrand]
    rw [h₀]
    ring
  have ht := he (hs.symm ▸ integrable_finsetSum _ hi)
    (by rw [log_test hf]; exact hn)
  rw [hs, integral_finsetSum _ hi, collision, log_test hf] at ht
  rw [divergence, ← ht]
  exact Finset.sum_congr rfl fun i _ => (hr i).differentiate.2.deriv

/-- Relativistic H theorem with the equality criterion of detailed balance.
Only the logarithmic test of the kinetic equation enters. -/
theorem h_theorem (hf : ∀ q, 0 < f x q)
    (hr : ∀ i, Regular μ (fun q => p q i) (line f x i) 0)
    (hn : Integrable (production (f x)) ν)
    (he : tested μ ν p f x (fun q => -log (f x q))) :
    0 ≤ divergence (current μ p f) x ∧
    (divergence (current μ p f) x = 0 ↔
      ∀ᵐ a ∂ν, pair (f x) a.1 = pair (f x) a.2) := by
  rw [balance hf hr hn he]
  exact ⟨integral_nonneg (fun a => (dissipation hf a).1), equilibrium hf hn⟩

end
end Theory.BoltzmannCurrent
