import FromAxioms.AntiDeSitter
import FromAxioms.Holography

/-!
# The rotating BTZ solution

Use ingoing coordinates v, q = log r, φ. Write k = 1/L², m = 8GM, a = 4GJ.
The line element on the angular cover is

    (m - k r²) dv² + 2r dv dq - 2a dv dφ + r² dφ².

Unlike stationary coordinates this chart has no pole at either horizon. We compute
the Levi-Civita connection and curvature and realize the metric on ordinary smooth
functions. Global causal structure and the angular quotient are separate issues.

See Bañados, Henneaux, Teitelboim and Zanelli, gr-qc/9302012.
-/

namespace FromAxioms.BTZ

open Matrix FromAxioms.Curvature
open FromAxioms.AntiDeSitter (expCoord expCoord_deriv expCoord_inverse)

section Coordinates

variable {A : Type*} [CommRing A] (k m a r u : A)

/-- The radial inverse metric in the areal coordinate, with u = 1/r. -/
def lapseSq : A := k * r ^ 2 - m + (a * u) ^ 2

def metric : Matrix (Fin 3) (Fin 3) A :=
  !![m - k * r ^ 2, r, -a; r, 0, 0; -a, 0, r ^ 2]

def inverse : Matrix (Fin 3) (Fin 3) A :=
  !![0, u, 0; u, u ^ 2 * lapseSq k m a r u, a * u ^ 3; 0, a * u ^ 3, u ^ 2]

def connection : Fin 3 → Matrix (Fin 3) (Fin 3) A :=
  ![!![k * r, 0, 0; k * lapseSq k m a r u, -(k * r), 0; k * a * u, 0, 0],
    !![0, 0, 0; -(k * r), 1, a * u; 0, 0, 1],
    !![0, 0, -r; 0, a * u, -lapseSq k m a r u; 0, 1, -(a * u)]]

theorem metric_symm : (metric k m a r)ᵀ = metric k m a r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric]

theorem metric_det : (metric k m a r).det = -r ^ 4 := by
  simp [metric, Matrix.det_fin_three]
  ring

theorem metric_inverse (hu : r * u = 1) :
    metric k m a r * inverse k m a r u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric, inverse, lapseSq, Matrix.mul_apply, Fin.sum_univ_three, hu] <;> grind

theorem torsion_free : TorsionFree (connection k m a r u) := by
  intro c i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [connection]

variable [Algebra ℝ A] (δ : Fin 3 → Derivation ℝ A A)

/-- All data needed for the coordinate calculation. -/
structure Chart : Prop where
  unit : r * u = 1
  scale : ∀ i, δ i k = 0
  mass : ∀ i, δ i m = 0
  spin : ∀ i, δ i a = 0
  radius : ∀ i, δ i r = if i = 1 then r else 0
  reciprocal : ∀ i, δ i u = if i = 1 then -u else 0

theorem compatible (H : Chart k m a r u δ) :
    Compatible δ (connection k m a r u) (metric k m a r) := by
  have hu := H.unit
  intro c
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [connection, metric, Matrix.mul_apply, Fin.sum_univ_three, lapseSq,
      Derivation.leibniz, Derivation.leibniz_pow, H.scale, H.mass, H.spin, H.radius] <;> grind

theorem levi_civita (H : Chart k m a r u δ) :
    leviCivita δ (metric k m a r) (inverse k m a r u) = connection k m a r u := by
  funext c
  exact (leviCivita_unique δ _ _ _ (metric_symm k m a r) (metric_inverse k m a r u H.unit)
    (torsion_free k m a r u) (compatible k m a r u δ H) c).symm

theorem curvature_vq (H : Chart k m a r u δ) :
    curvature δ (connection k m a r u) 0 1 =
      !![-(k * r), 0, 0; k * (m - k * r ^ 2), k * r, -(k * a); 0, 0, 0] := by
  have hu := H.unit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curvature, connection, lapseSq,
      Derivation.leibniz, Derivation.leibniz_pow, H.scale, H.mass, H.spin, H.radius,
      H.reciprocal] <;> grind

theorem curvature_vφ (H : Chart k m a r u δ) :
    curvature δ (connection k m a r u) 0 2 =
      !![k * a, 0, -(k * r ^ 2); 0, 0, 0; k * (m - k * r ^ 2), k * r, -(k * a)] := by
  have hu := H.unit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curvature, connection, lapseSq,
      Derivation.leibniz, Derivation.leibniz_pow, H.scale, H.mass, H.spin, H.radius,
      H.reciprocal] <;> grind

theorem curvature_qφ (H : Chart k m a r u δ) :
    curvature δ (connection k m a r u) 1 2 =
      !![0, 0, 0; k * a, 0, -(k * r ^ 2); k * r, 0, 0] := by
  have hu := H.unit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curvature, connection, lapseSq,
      Derivation.leibniz, Derivation.leibniz_pow, H.scale, H.mass, H.spin, H.radius,
      H.reciprocal] <;> grind

/-- All components have the AdS constant-curvature form. Rotation and mass are free. -/
theorem local_ads (H : Chart k m a r u δ) (i j c e : Fin 3) :
    curvature δ (leviCivita δ (metric k m a r) (inverse k m a r u)) c e i j =
      -k * ((if i = c then metric k m a r e j else 0) -
        (if i = e then metric k m a r c j else 0)) := by
  rw [levi_civita k m a r u δ H]
  have h01 := curvature_vq k m a r u δ H
  have h02 := curvature_vφ k m a r u δ H
  have h12 := curvature_qφ k m a r u δ H
  have h10 := (curvature_antisymm δ (connection k m a r u) 1 0).trans (congrArg Neg.neg h01)
  have h20 := (curvature_antisymm δ (connection k m a r u) 2 0).trans (congrArg Neg.neg h02)
  have h21 := (curvature_antisymm δ (connection k m a r u) 2 1).trans (congrArg Neg.neg h12)
  fin_cases c <;> fin_cases e <;> simp [curvature_self, h01, h02, h12, h10, h20, h21] <;>
    fin_cases i <;> fin_cases j <;> simp [metric] <;> ring

end Coordinates

section Smooth

/-- Smooth coordinates with r > 0 and a free angular coordinate on the cover. -/
noncomputable def radius := expCoord (1 : Fin 3) 1
noncomputable def reciprocal := expCoord (1 : Fin 3) (-1)
noncomputable def constFn := algebraMap ℝ (SmoothFn 3)

theorem smooth_chart (k m a : ℝ) :
    Chart (constFn k) (constFn m) (constFn a) radius reciprocal (smoothD 3) := by
  refine ⟨expCoord_inverse _ _, fun i => Derivation.map_algebraMap _ _,
    fun i => Derivation.map_algebraMap _ _, fun i => Derivation.map_algebraMap _ _, ?_, ?_⟩
  · intro i
    simp [radius, expCoord_deriv, eq_comm]
  · intro i
    simp [reciprocal, expCoord_deriv, eq_comm]

noncomputable def btz (L G M J : ℝ) :=
  metric (constFn (1 / L ^ 2)) (constFn (8 * G * M)) (constFn (4 * G * J)) radius

noncomputable def btzInv (L G M J : ℝ) :=
  inverse (constFn (1 / L ^ 2)) (constFn (8 * G * M)) (constFn (4 * G * J)) radius reciprocal

theorem smooth_inverse (L G M J : ℝ) : btz L G M J * btzInv L G M J = 1 :=
  metric_inverse _ _ _ _ _ (expCoord_inverse _ _)

theorem btz_curvature (L G M J : ℝ) (i j c e : Fin 3) :
    curvature (smoothD 3) (leviCivita (smoothD 3) (btz L G M J) (btzInv L G M J))
      c e i j = (-1 / L ^ 2) • ((if i = c then btz L G M J e j else 0) -
        (if i = e then btz L G M J c j else 0)) := by
  rw [btz, btzInv, local_ads _ _ _ _ _ _ (smooth_chart _ _ _), Algebra.smul_def,
    neg_div, map_neg]
  rfl

theorem btz_ricci (L G M J : ℝ) :
    ricci (smoothD 3) (leviCivita (smoothD 3) (btz L G M J) (btzInv L G M J)) =
      (-2 / L ^ 2) • btz L G M J := by
  rw [AntiDeSitter.ricci_of_curvature _ _ _ _ (btz_curvature L G M J)
    (metric_symm _ _ _ _)]
  congr 1
  norm_num
  ring

/-- The rotating black hole solves the vacuum field equation with Λ = -1/L². -/
theorem btz_einstein (L G M J : ℝ) :
    einstein (smoothD 3) (leviCivita (smoothD 3) (btz L G M J) (btzInv L G M J))
      (btz L G M J) (btzInv L G M J) + (-1 / L ^ 2) • btz L G M J = 0 := by
  apply AntiDeSitter.vacuum_of_ricci _ _ _ _ _ _ (metric_symm _ _ _ _)
    (smooth_inverse L G M J) (btz_ricci L G M J)
  norm_num
  ring

end Smooth

/-! ## Stationary form and the horizons -/

open Real

/-- The squared lapse in stationary coordinates. -/
noncomputable def lapse (L G M J r : ℝ) :=
  lapseSq (1 / L ^ 2) (8 * G * M) (4 * G * J) r r⁻¹

/-- Squared norm in our ingoing chart. -/
noncomputable def normSq (L G M J r : ℝ) (X : Fin 3 → ℝ) :=
  X ⬝ᵥ (metric (1 / L ^ 2) (8 * G * M) (4 * G * J) r *ᵥ X)

/-- The stationary BTZ line element is the pullback away from zeros of the lapse.
The three entries on the left are dv, dq and the ingoing angular differential. -/
theorem stationary_form (L G M J r dt dr dφ : ℝ) (hr : r ≠ 0) (hF : lapse L G M J r ≠ 0) :
    normSq L G M J r ![dt + dr / lapse L G M J r, dr / r,
        dφ + 4 * G * J / r ^ 2 * (dr / lapse L G M J r)] =
      -lapse L G M J r * dt ^ 2 + dr ^ 2 / lapse L G M J r +
        r ^ 2 * (dφ - 4 * G * J / r ^ 2 * dt) ^ 2 := by
  have h : 8 * G * M - 1 / L ^ 2 * r ^ 2 =
      -lapse L G M J r + (4 * G * J * r⁻¹) ^ 2 := by unfold lapse lapseSq; ring
  simp [normSq, metric, dotProduct, Matrix.mulVec, Fin.sum_univ_three, -one_div, h]
  field_simp
  ring

/-- Parametrize by outer radius p and signed inner radius q. Reversing rotation
changes the signs of q and J. -/
noncomputable def mass (L G p q : ℝ) := (p ^ 2 + q ^ 2) / (8 * G * L ^ 2)
noncomputable def spin (L G p q : ℝ) := p * q / (4 * G * L)
noncomputable def angularVelocity (L p q : ℝ) := q / (L * p)
noncomputable def surfaceGravity (L p q : ℝ) := (p ^ 2 - q ^ 2) / (L ^ 2 * p)

variable {L G p q r : ℝ}

theorem lapse_factors (hL : L ≠ 0) (hG : G ≠ 0) (hr : r ≠ 0) (p q : ℝ) :
    lapse L G (mass L G p q) (spin L G p q) r =
      (r ^ 2 - p ^ 2) * (r ^ 2 - q ^ 2) / (L ^ 2 * r ^ 2) := by
  unfold lapse lapseSq mass spin
  field_simp
  ring

theorem horizons (hL : L ≠ 0) (hG : G ≠ 0) (hp : 0 < p) (hr : 0 < r) (q : ℝ) :
    lapse L G (mass L G p q) (spin L G p q) r = 0 ↔ r = p ∨ r = |q| := by
  have hq : r ^ 2 = q ^ 2 ↔ r = |q| := by
    rw [← sq_abs q]
    exact sq_eq_sq₀ hr.le (abs_nonneg _)
  rw [lapse_factors hL hG hr.ne', div_eq_zero_iff, or_iff_left (by positivity),
    mul_eq_zero, sub_eq_zero, sub_eq_zero, sq_eq_sq₀ hr.le hp.le, hq]

theorem exterior_lapse_pos (hL : L ≠ 0) (hG : G ≠ 0) (hq : |q| ≤ p) (hr : p < r) :
    0 < lapse L G (mass L G p q) (spin L G p q) r := by
  have hp := (abs_nonneg q).trans hq
  have hr' := hp.trans_lt hr
  rw [lapse_factors hL hG hr'.ne']
  exact div_pos (mul_pos (sub_pos.mpr (by nlinarith))
    (sub_pos.mpr (by
      rw [← sq_abs q]
      exact pow_lt_pow_left₀ (hq.trans_lt hr) (abs_nonneg q) (by decide)))) (by positivity)

/-- The outer surface has a tangent null generator. -/
theorem horizon_null (hL : L ≠ 0) (hG : G ≠ 0) (hp : p ≠ 0) (q : ℝ) :
    normSq L G (mass L G p q) (spin L G p q) p ![1, 0, angularVelocity L p q] = 0 := by
  simp [normSq, metric, dotProduct, Matrix.mulVec, Fin.sum_univ_three, mass, spin,
    angularVelocity]
  field_simp
  ring

/-- For a constant-component field X, its acceleration is Γ(X,X). -/
noncomputable def acceleration (L G M J r : ℝ) (X : Fin 3 → ℝ) (i : Fin 3) :=
  ∑ j, ∑ b, connection (1 / L ^ 2) (8 * G * M) (4 * G * J) r r⁻¹ j i b * X j * X b

/-- Compute κ from ∇_χ χ = κχ on the outer horizon with χ = ∂ᵥ + Ω∂ᵩ. -/
theorem generator_acceleration (hL : L ≠ 0) (hG : G ≠ 0) (hp : p ≠ 0) (q : ℝ) :
    acceleration L G (mass L G p q) (spin L G p q) p ![1, 0, angularVelocity L p q] =
      surfaceGravity L p q • ![1, 0, angularVelocity L p q] := by
  have hf : lapseSq (1 / L ^ 2) (8 * G * mass L G p q) (4 * G * spin L G p q) p p⁻¹ = 0 := by
    change lapse _ _ _ _ _ = 0
    rw [lapse_factors hL hG hp, sub_self, zero_mul, zero_div]
  funext i
  fin_cases i <;> simp [acceleration, connection, Fin.sum_univ_three, -one_div, hf]
  all_goals simp only [angularVelocity, surfaceGravity, spin]; field_simp; ring

/-! ## Area entropy, temperature and Cardy's expression

In units ℏ = c = k_B = 1. We use the area law and the temperature assignment κ/(2π).
The comparison uses the Brown-Henneaux central charge and the leading Cardy formula,
without assuming a microscopic derivation of either.
-/

noncomputable def entropy (G p : ℝ) := 2 * π * p / (4 * G)
noncomputable def temperature (L p q : ℝ) := surfaceGravity L p q / (2 * π)

theorem temperature_nonneg (hL : 0 < L) (hp : 0 < p) (hq : |q| ≤ p) :
    0 ≤ temperature L p q := by
  have h : q ^ 2 ≤ p ^ 2 := by
    rw [← sq_abs q]
    exact pow_le_pow_left₀ (abs_nonneg _) hq _
  exact div_nonneg (div_nonneg (sub_nonneg.mpr h) (by positivity)) (by positivity)

theorem extremal (hL : 0 < L) (hp : 0 < p) (q : ℝ) :
    temperature L p q = 0 ↔ p = |q| := by
  unfold temperature surfaceGravity
  rw [div_eq_zero_iff, or_iff_left (by positivity), div_eq_zero_iff,
    or_iff_left (by positivity), sub_eq_zero, ← sq_abs q, sq_eq_sq₀ hp.le (abs_nonneg _)]

/-- The first law for every differentiable variation of the two radii. -/
theorem first_law (hL : 0 < L) (hG : 0 < G) (P Q : ℝ → ℝ) (t v w : ℝ)
    (hP : HasDerivAt P v t) (hQ : HasDerivAt Q w t) (hp : 0 < P t) :
    deriv (fun s => mass L G (P s) (Q s)) t =
      temperature L (P t) (Q t) * deriv (fun s => entropy G (P s)) t +
        angularVelocity L (P t) (Q t) * deriv (fun s => spin L G (P s) (Q s)) t := by
  have hM := ((hP.pow 2).fun_add (hQ.pow 2)).div_const (8 * G * L ^ 2)
  have hS := (hP.const_mul (2 * π)).div_const (4 * G)
  have hJ := (hP.fun_mul hQ).div_const (4 * G * L)
  simp only [Pi.pow_apply] at hM
  unfold mass entropy spin
  rw [hM.deriv, hS.deriv, hJ.deriv]
  unfold temperature surfaceGravity angularVelocity
  have hπ := Real.pi_pos
  field_simp
  ring

noncomputable def cardy (c Eplus Eminus : ℝ) :=
  2 * π * (Real.sqrt (c * Eplus / 6) + Real.sqrt (c * Eminus / 6))

theorem chiral_energies (hL : 0 < L) (hG : 0 < G) (p q : ℝ) :
    (mass L G p q * L + spin L G p q) / 2 = (p + q) ^ 2 / (16 * G * L) ∧
    (mass L G p q * L - spin L G p q) / 2 = (p - q) ^ 2 / (16 * G * L) := by
  unfold mass spin
  constructor <;> field_simp <;> ring

/-- The two square roots add to the outer circumference in Planck units. This covers
both signs of angular momentum and the extremal limit. -/
theorem rotating_cardy (hL : 0 < L) (hG : 0 < G) (hq : |q| ≤ p) :
    cardy (Holography.brownHenneaux L G)
      ((mass L G p q * L + spin L G p q) / 2) ((mass L G p q * L - spin L G p q) / 2)
      = entropy G p := by
  have hs : ∀ x : ℝ, 0 ≤ x →
      Real.sqrt (Holography.brownHenneaux L G * (x ^ 2 / (16 * G * L)) / 6) = x / (8 * G) := by
    intro x hx
    have he : Holography.brownHenneaux L G * (x ^ 2 / (16 * G * L)) / 6 =
        (x / (8 * G)) ^ 2 := by unfold Holography.brownHenneaux; field_simp; ring
    rw [he, Real.sqrt_sq (by positivity)]
  obtain ⟨hp, hm⟩ := chiral_energies hL hG p q
  obtain ⟨h₁, h₂⟩ := abs_le.mp hq
  rw [cardy, hp, hm, hs _ (by linarith), hs _ (by linarith), entropy]
  ring

/-! ## The three-dimensional Hawking-Page comparison

At fixed temperature and zero angular momentum we compare the black hole free
energy M - TS with that of thermal AdS. Its classical vacuum energy is -1/(8G).
Here the comparison is between these two classical saddles only.
-/

noncomputable def thermalAdS (G : ℝ) := -1 / (8 * G)
noncomputable def free (L G T p : ℝ) := mass L G p 0 - T * entropy G p
noncomputable def equilibrium (L T : ℝ) := 2 * π * L ^ 2 * T
noncomputable def critical (L : ℝ) := 1 / (2 * π * L)

theorem thermal_lapse (hG : 0 < G) (L r : ℝ) :
    lapse L G (thermalAdS G) 0 r = 1 + r ^ 2 / L ^ 2 := by
  unfold lapse lapseSq thermalAdS
  field_simp
  ring

theorem equilibrium_temperature (hL : 0 < L) {T : ℝ} (hT : 0 < T) :
    temperature L (equilibrium L T) 0 = T := by
  unfold temperature surfaceGravity equilibrium
  have hπ := Real.pi_pos
  field_simp
  ring

theorem free_energy_gap (hL : 0 < L) (hG : 0 < G) (T p : ℝ) :
    free L G T p - free L G T (equilibrium L T) =
      (p - equilibrium L T) ^ 2 / (8 * G * L ^ 2) := by
  unfold free mass equilibrium entropy
  field_simp
  ring

theorem free_energy_minimum (hL : 0 < L) (hG : 0 < G) (T p : ℝ) :
    free L G T (equilibrium L T) ≤ free L G T p ∧
    (free L G T (equilibrium L T) = free L G T p ↔ p = equilibrium L T) := by
  rw [← sub_nonneg, eq_comm, ← sub_eq_zero, free_energy_gap hL hG,
    div_eq_zero_iff, or_iff_left (by positivity), sq_eq_zero_iff, sub_eq_zero]
  exact ⟨by positivity, Iff.rfl⟩

theorem phase_gap (hL : 0 < L) (hG : 0 < G) (T : ℝ) :
    free L G T (equilibrium L T) - thermalAdS G =
      ((2 * π * L) * (1 + 2 * π * L * T) / (8 * G)) * (critical L - T) := by
  unfold free mass equilibrium entropy thermalAdS critical
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The crossing is unique. Below 1/(2πL) thermal AdS wins, above it the black hole wins. -/
theorem hawking_page (hL : 0 < L) (hG : 0 < G) {T : ℝ} (hT : 0 ≤ T) :
    (thermalAdS G < free L G T (equilibrium L T) ↔ T < critical L) ∧
    (free L G T (equilibrium L T) = thermalAdS G ↔ T = critical L) ∧
    (free L G T (equilibrium L T) < thermalAdS G ↔ critical L < T) := by
  have hk : 0 < (2 * π * L) * (1 + 2 * π * L * T) / (8 * G) := by positivity
  have he := phase_gap hL hG T
  constructor
  · rw [← sub_pos, he, mul_pos_iff_of_pos_left hk, sub_pos]
  constructor
  · rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hk.ne', sub_eq_zero, eq_comm]
  · rw [← sub_neg, he, ← mul_zero ((2 * π * L) * (1 + 2 * π * L * T) / (8 * G)),
      mul_lt_mul_iff_right₀ hk, sub_neg]

theorem crossing_radius (hL : 0 < L) : equilibrium L (critical L) = L := by
  unfold equilibrium critical
  have hπ := Real.pi_pos
  field_simp

end FromAxioms.BTZ
