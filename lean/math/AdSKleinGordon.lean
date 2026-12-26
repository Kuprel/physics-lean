import math.AdSJacobiMass
import math.CylinderSeries

/-!
# Mode by mode comparison on AdS₅

The angular wave has unit norm for the probability measure on the three-sphere.
In x = cos² ρ the Jacobian contributes 1/2 and the positive-frequency
Klein–Gordon current contributes twice the energy. We keep the boundary
value of the radial polynomial fixed, including the BF mode.
-/
namespace Theory.AdSFive
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory AdSNormal

/-- The boundary dimension is p+2, the radial excitation is n and the
angular momentum is l. -/
def energy (p n l : ℕ) := 2*n + l + (p+2)

def radialWave (p n l : ℕ) := mode 4 l ((p:ℝ)+2) n

def kg (p n l : ℕ) : ℝ :=
  energy p n l * ∫ x in Ioo (0:ℝ) 1, bulkWeight 4 x * radialWave p n l x ^ 2

theorem energy_pos (p n l : ℕ) : 0 < energy p n l := by unfold energy; omega

theorem wave_equation (p n l : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    radial 4 l (((p:ℝ)+2)*(p-2)) (radialWave p n l) x =
      (energy p n l:ℝ)^2 * radialWave p n l x := by
  rw [radialWave, mode_eigen _ _ _ _ (by ring) (by unfold left; linarith [Nat.cast_nonneg (α := ℝ) p])
    _ hx, energy]
  push_cast
  rfl

theorem wave_boundary (p n l : ℕ) :
    Tendsto (fun x => radialWave p n l x / x ^ (((p:ℝ)+2)/2)) (𝓝[>] (0:ℝ)) (𝓝 1) :=
  mode_boundary _ _ _ _

theorem left_eq (p : ℕ) : left 4 ((p:ℝ)+2) = (p:ℝ)+1 := by unfold left; ring
theorem right_eq (l : ℕ) : right 4 l = (l:ℝ)+1+1 := by unfold right; ring

theorem wave_normalizable (p n l : ℕ) : Normalizable 4 (radialWave p n l) := by
  rw [radialWave, mode_normalizable _ _ _ (by rw [right_eq]; positivity), left_eq]
  positivity

theorem overlap (p n m l : ℕ) :
    (∫ x in Ioo (0:ℝ) 1, bulkWeight 4 x * (radialWave p n l x * radialWave p m l x)) =
      if n = m then jacobiMass (p+1) (↑l+1+1) n else 0 := by
  have h : (∫ x in Ioo (0:ℝ) 1, bulkWeight 4 x * (radialWave p n l x * radialWave p m l x)) =
      ∫ x in Ioo (0:ℝ) 1, weight (p+1) (↑l+1+1) x *
        (poly (p+1) (↑l+1+1) n x * poly (p+1) (↑l+1+1) m x) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only [radialWave, mode]
    rw [mul_mul_mul_comm (envelope _ _ x) _ (envelope _ _ x), ← sq, ← mul_assoc,
      measure_identity _ _ _ hx, left_eq, right_eq]
  rw [h]
  split
  · subst m; rfl
  · exact orthogonal (by positivity) (by positivity) ‹n ≠ m›

theorem kg_factor (p n l : ℕ) :
    kg p n l * (radialFactor p (l+1) n : ℝ) = 1 := by
  rw [kg]
  simp only [sq, overlap, ite_true]
  have e := jacobiMass_formula p (l+1) n
  push_cast at e
  unfold energy
  push_cast
  convert! e using 1
  ring

theorem kg_pos (p n l : ℕ) : 0 < kg p n l := by
  have he := kg_factor p n l
  obtain h|h := (mul_pos_iff.mp (he.symm ▸ zero_lt_one : (0:ℝ) < kg p n l * radialFactor p (l+1) n))
  · exact h.1
  · exact (not_lt_of_ge (Nat.cast_nonneg _) h.2).elim

/-- The independent binomial calculation on the boundary gives exactly
the reciprocal radial norm times the angular addition factor. -/
theorem match_level (p n l : ℕ) :
    ((l:ℝ)+1) / kg p n l = Cylinder.level p n l := by
  have e : Cylinder.level p n l = (l+1) * radialFactor p (l+1) n := by
    rw [Cylinder.level, Cylinder.bin, Cylinder.bin, radialFactor, mul_assoc,
      show n+l+1+p = n+p+(l+1) by omega]
  rw [e, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_iff (kg_pos _ _ _).ne',
    mul_assoc, mul_comm (radialFactor p (l+1) n:ℝ), kg_factor, mul_one]

theorem bf_norm (n l : ℕ) : kg 0 n l = 1 := by
  simpa [radialFactor] using kg_factor 0 n l

end
end Theory.AdSFive
