import math.PhotonDerivatives
import math.PhotonSmearing

/-!
# Spacelike symmetry of scalar and quadratic pairings

Remove the energy cutoff on the Fourier side by dominated convergence.
Compare with the spacetime calculation to prove symmetry. The same
symmetry holds with any pair of linear momentum factors, by moving
one derivative onto each of the tests.
-/
namespace Theory.MaxwellReadings.LightKernel
noncomputable section
open MeasureTheory SpinFrame Filter Topology

theorem momentum_limit (f g : Scalar) :
    Tendsto (fun ε => ∫ p, (smooth ε (cone p) : ℂ) * data f g p ∂MaxwellPackets.μ)
      (𝓝[>] 0) (𝓝 (∫ p, data f g p ∂MaxwellPackets.μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖data f g p‖)
    (Eventually.of_forall fun ε => ?_) ?_ (integrable f g).norm (Eventually.of_forall fun p => ?_)
  · have hc : Continuous (fun p => (smooth ε (cone p) : ℂ)) := by
      simp only [smooth,cone_energy]
      fun_prop
    exact hc.aestronglyMeasurable.mul (integrable f g).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [chart_ae] with p hp
    have hq : 0 ≤ cone p 0 := (add_pos hp.1.1 hp.1.2).le
    rw [norm_mul,Complex.norm_real,smooth,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hε)) hq))
  · have c : Continuous (fun ε => (smooth ε (cone p) : ℂ) * data f g p) := by
      unfold smooth
      fun_prop
    simpa [smooth] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

variable {f g : Scalar}

theorem null_pairing (h : Apart f g) : (∫ p, data f g p ∂MaxwellPackets.μ) = pairing f g := by
  apply tendsto_nhds_unique (momentum_limit f g)
  apply (smear_limit h).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε using smear_fourier hε f g

theorem swap (h : Apart f g) :
    (∫ p, data f g p ∂MaxwellPackets.μ) = ∫ p, data g f p ∂MaxwellPackets.μ := by
  rw [null_pairing h,null_pairing h.symm,symmetric]

/-- A multiplier has symmetric integrals against all spacelike pairs.
Integrability is required for every pair, so these multipliers add. -/
structure Local (P : Four → ℂ) : Prop where
  finite : ∀ f g, Integrable (fun p => data f g p * P (cone p)) MaxwellPackets.μ
  exchange : ∀ {f g}, Apart f g →
    (∫ p, data f g p * P (cone p) ∂MaxwellPackets.μ) =
      ∫ p, data g f p * P (cone p) ∂MaxwellPackets.μ

theorem Local.add {P Q : Four → ℂ} (a : Local P) (b : Local Q) :
    Local (fun q => P q + Q q) := by
  constructor
  · intro f g
    simp_rw [mul_add]
    exact (a.finite f g).add (b.finite f g)
  · intro f g h
    simp_rw [mul_add]
    rw [integral_add (a.finite f g) (b.finite f g),integral_add (a.finite g f) (b.finite g f),
      a.exchange h,b.exchange h]

theorem Local.mul {P : Four → ℂ} (a : Local P) (c : ℂ) :
    Local (fun q => P q * c) := by
  constructor
  · intro f g
    simp_rw [← mul_assoc]
    exact (a.finite f g).mul_const _
  · intro f g h
    simp_rw [← mul_assoc]
    rw [integral_mul_const,integral_mul_const,a.exchange h]

theorem data_derivative (f g : Scalar) (i j : Fin 4) (p : Point) :
    data f g p * ((cone p i : ℂ) * (cone p j : ℂ)) =
      data (slope (direction i) f) (slope (direction j) g) p := by
  rw [data,data,symbol_derivative,symbol_derivative,Pi.neg_apply,Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem local_square (i j : Fin 4) : Local (fun q => (q i : ℂ) * (q j : ℂ)) := by
  constructor
  · intro f g
    simp_rw [data_derivative]
    exact integrable _ _
  · intro f g h
    simp_rw [data_derivative]
    rw [swap (h.slopes _ _)]
    apply integral_congr_ae
    filter_upwards with p
    rw [← data_derivative,← data_derivative,mul_comm (cone p j : ℂ)]

end
end Theory.MaxwellReadings.LightKernel
