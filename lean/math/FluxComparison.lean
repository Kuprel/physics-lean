import math.FluxGiant
import math.D3MatrixScan

/-!
# Matching a centered classical hole to a traceless matrix transition

The matrix calculation uses a rationally weighted trace measurement.
The classical calculation uses the scalar of a binary droplet with
specified area, dipole and angular momentum. The sign convention
and the light-state factor occur only in the signed comparison.
-/
namespace Theory.Giant.Comparison
noncomputable section
set_option autoImplicit false
open Filter Topology Sea Droplet

variable {K : ℕ → ℕ} {a Y Z : ℝ} {q : ℕ}

theorem growing_charge (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (b : 0 < a) :
    Tendsto K atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (e.pos_mul_atTop b tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)

theorem classical_value (ha : a ≤ 1) (q : ℕ) (Y : ℝ) :
    -Multipole.window q Y (Flux.anchor a) / (Real.sqrt q:ℂ) = heightProfile q a Y := by
  have t : Real.sqrt ((1-a)^q / q) = Real.sqrt (1-a)^q / Real.sqrt q := by
    rw [Real.sqrt_div (pow_nonneg (sub_nonneg.mpr ha) _)]
    congr 1
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (1-a)^q),← pow_mul,
      Nat.mul_comm,pow_mul,Real.sq_sqrt (sub_nonneg.mpr ha)]
  rw [Multipole.window,Multipole.damping,Flux.anchor_norm ha,heightProfile,coefficientAt,t,
    Complex.ofReal_div,Complex.ofReal_pow,Sea.attenuation,Sea.fraction,Flux.anchor,← neg_one_mul (Real.sqrt (1-a):ℂ),
    mul_pow]
  simp only [Complex.ofReal_pow]
  ring

theorem classical_limit (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => Flux.normalized N (K N) q Y) atTop (𝓝 (heightProfile q a Y)) := by
  rw [← classical_value ha.2]
  exact Flux.anchor_limit e ha u hy

theorem matrix_limit (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => matrixScan N (K N) q Y) atTop (𝓝 (heightProfile q a Y)) := by
  simp only [matrixScan_eq _ _ _ hy]
  exact fixed_height h (growing_charge e ha.1) e ha.2 u hy

theorem signed_match (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => matrixScan N (K N) q Y - Flux.normalized N (K N) q Y)
      atTop (𝓝 0) := by
  simpa only [sub_self] using (matrix_limit h e ha u hy).sub (classical_limit e ha u hy)

theorem ratios (h : ∀ᶠ N in atTop, K N ≤ N)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (u : 2 ≤ q) (hy : 0 < Y) (hz : 0 < Z) :
    (∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((K N:ℝ)/N) (Flux.giant N (K N))) ∧
    Tendsto (fun N => matrixRatio N (K N) q Y Z) atTop (𝓝 (ratioAt q a Y Z)) ∧
    ∀ D : ℕ → ℂ → ℝ, (∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((K N:ℝ)/N) (D N)) →
      Tendsto (fun N => Flux.quotient (D N) N q Y Z) atTop (𝓝 (ratioAt q a Y Z)) := by
  refine ⟨Flux.admissible h e ⟨ha.1,ha.2.le⟩,?_,fun _ c => Flux.quotient_limit c e ha u hy hz⟩
  simp only [matrixRatio_eq _ _ _ hy hz]
  exact contrast_limit h (growing_charge e ha.1) e ha.2 u hy hz

end
end Theory.Giant.Comparison
