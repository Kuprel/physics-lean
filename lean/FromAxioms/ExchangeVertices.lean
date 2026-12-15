import FromAxioms.SmearedSpin
import FromAxioms.ParticleExchange

/-!
# The parity of the measured exchange factors in a vertex

The factors are initially complex. Each is measured by one localized
pair of operators with covariant exchange and a nonzero spectral test.
The spin labels of tensor components allow extra pairs of indices.
-/
namespace FromAxioms.ExchangeVertices
open MeasureTheory Filter Topology SpectralBoost LocalSpin SpinStatistics
open Matrix Finset SpinParticle
noncomputable section

structure Probe (A : Type*) [Ring A] [Algebra ℂ A] (n : ℕ) (ε : ℂ) where
  k : ℕ
  S : Spectrum (n + 2*k)
  T : Spectrum (n + 2*k)
  σ : Measure ℝ
  [finite : IsFiniteMeasure σ]
  a : ℝ
  ha : 0 < a
  support : ∀ᵐ r ∂σ, a ≤ r
  nonempty : σ ≠ 0
  signal : S.μ ≠ 0
  X : A
  Y : A
  vac : A →ₗ[ℂ] ℂ
  forward : Tendsto (fun t => ∫ r, W S t r ∂σ) (𝓝[>] 0) (𝓝 (vac (X*Y)))
  reverse : Tendsto (fun t => ∫ r, W T t (-r) ∂σ) (𝓝[>] 0) (𝓝 (vac (Y*X)))
  z : (Fin 4 → ℝ) → ℂ
  x : Fin 4 → ℝ
  spacelike : 0 < interval x
  frame : ∀ Λ, IsFrameChange Λ → IsProper Λ → KeepsTime Λ → z (Λ *ᵥ x) = z x
  xy : X*Y = z x • (Y*X)
  yx : Y*X = z (-x) • (X*Y)
  reading : ε = z x

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem sign {n : ℕ} {ε : ℂ} (p : Probe A n ε) : ε = (-1)^n := by
  let := p.finite
  have h := (SmearedSpin.covariant_exchange p.S p.σ p.ha p.support p.T p.X p.Y
    p.nonempty p.signal p.vac p.forward p.reverse p.z p.x p.spacelike p.frame p.xy p.yx).1
  rw [p.reading,h,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

def oddLegs (ε : ι → ℂ) := (univ.filter fun i => ε i = -1).card

theorem parity (n : ι → ℕ) (ε : ι → ℂ) (p : ∀ i, Probe A (n i) (ε i))
    (V : MultilinearMap ℂ H ℂ) (hv : ∃ w, V w ≠ 0)
    (sym : ∀ w, V (fun i => ((-1:ℂ)^n i) • w i) = V w) :
    Even (oddLegs ε) := by
  obtain ⟨w,hw⟩ := hv
  have h := sym w
  rw [V.map_smul_univ,smul_eq_mul,mul_eq_right₀ hw] at h
  have hε (i : ι) : ((-1:ℂ)^n i) = if ε i = -1 then -1 else 1 := by
    rw [sign (p i)]
    rcases Nat.even_or_odd (n i) with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]
  simp_rw [hε] at h
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp
  simpa [oddLegs,← prod_filter] using h

end
end FromAxioms.ExchangeVertices
