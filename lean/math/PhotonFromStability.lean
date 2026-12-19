import math.PhotonStability
import math.PhotonFrames

/-!
# From the energy floor and a propagating light mode to Maxwell

The model inputs are the two-vector field content, its local quadratic
action family, the specified trial energies, and a free null wave with
nonzero field strength. the energy bound fixes the derivative coefficients even for
a massive light species. The null wave selects the massless branch.
The frame statement uses the project's causal order and clock calibration.
-/
namespace Theory.PhotonFromStability
noncomputable section
open Matrix Forces MassiveResponse PhotonAction PhotonElimination PhotonExpansion
  PhotonBounds PhotonCalibration PhotonEnergy PhotonStability PhotonFrames
  PremiseLinks PhysicalInputs

def extremum (M g b d u v : ℝ) (k J A B : Vec) : Prop :=
  ∀ X Y : Vec, HasDerivAt (fun t : ℝ =>
    density M g b d u v k (A + t • X) (B + t • Y) - kdot J (A + t • X)) 0 0

variable {M g b d u v L E : ℝ} {k : Vec}

/-- A mass term shifts the current in the first variation by u A. -/
private theorem mass_term (M g u : ℝ) (k J A B : Vec) :
    extremum M g (-1) (-g) u 0 k J A B ↔ stationary M g k (J - u • A) A B := by
  have aux (X Y : Vec) :
      (fun t : ℝ => density M g (-1) (-g) u 0 k (A + t • X) (B + t • Y) -
        kdot J (A + t • X)) =
      fun t : ℝ => action M g (-1) (-g) 0 k (A + t • X) (B + t • Y) -
        kdot (J - u • A) (A + t • X) + u / 2 * (t^2 * kdot X X - kdot A A) := by
    funext t
    rw [PhotonEnergy.density, symmetric (J - u • A) _, sub_eq_add_neg J, ← neg_one_smul ℝ (u • A),
      add_right (A + t • X) J, scale_right (A + t • X), scale_right (A + t • X),
      symmetric (A + t • X) J,
      symmetric (A + t • X) A]
    simp only [action, add_right, scale_right]
    rw [symmetric (A + t • X) A, symmetric (A + t • X) X, add_right, add_right,
      scale_right, scale_right, symmetric X A]
    ring
  have hc (X : Vec) :
      HasDerivAt (fun t : ℝ => u / 2 * (t^2 * kdot X X - kdot A A)) 0 0 := by
    simpa using ((((hasDerivAt_pow 2 (0 : ℝ)).mul_const (kdot X X)).sub_const
      (kdot A A)).const_mul (u/2))
  constructor
  · intro h X Y
    have ht := h X Y
    rw [aux] at ht
    simpa using ht.fun_sub (hc X)
  · intro h X Y
    rw [aux]
    simpa using (h X Y).fun_add (hc X)

/-- An observable null mode of the free two-field equations. A pure
gauge potential has zero field strength and cannot witness this test. -/
def lightMode (M g b d u v : ℝ) : Prop :=
  ∃ (k A B : Vec) (i j : Fin 4), ksq k = 0 ∧ k i * A j - k j * A i ≠ 0 ∧
    extremum M g b d u v k 0 A B
end
end Theory.PhotonFromStability

namespace Theory.PhotonFromStability
noncomputable section
open Matrix Forces MassiveResponse PhotonAction PhotonElimination PhotonExpansion
  PhotonBounds PhotonCalibration PhotonEnergy PhotonStability PhotonFrames
  PremiseLinks PhysicalInputs

variable {M g b d u v L E : ℝ} {k : Vec}

theorem solved (floor : EnergyFloor (Set.range (energy M g b d u v)) L)
    (hm : 0 < M) (hk : |ksq k| < M^2) (J A : Vec) :
    (∃ B, extremum M g b d u v k J A B) ↔ effective M g k A + u • A = J := by
  obtain ⟨rfl, rfl, rfl, _, _⟩ := restrictions floor
  simp_rw [mass_term]
  rw [full_solution hm hk, eq_sub_iff_add_eq]

/-- On a null momentum, including zero, the transverse kinetic terms
vanish. Only the mass terms and two multiples of the momentum remain.
This computation is independent of stability and of the sign of M. -/
theorem free_null_iff {A B : Vec} (hk : ksq k = 0) :
    extremum M g b d u v k 0 A B ↔
      u • A + (b * kdot k A + d * kdot k B) • k = 0 ∧
      M^2 • B + (d * kdot k A + (v-1) * kdot k B) • k = 0 := by
  let P := u • A + (b * kdot k A + d * kdot k B) • k
  let Q := M^2 • B + (d * kdot k A + (v-1) * kdot k B) • k
  have variation (X Y : Vec) : HasDerivAt (fun t : ℝ =>
      density M g b d u v k (A + t • X) (B + t • Y) - kdot 0 (A + t • X))
      (kdot P X + kdot Q Y) 0 := by
    have expansion : (fun t : ℝ =>
        density M g b d u v k (A + t • X) (B + t • Y) - kdot 0 (A + t • X)) =
        fun t : ℝ => density M g b d u v k A B + t * (kdot P X + kdot Q Y) +
          t^2 * density M g b d u v k X Y := by
      funext t
      rw [symmetric 0, zero_right, symmetric P, symmetric Q]
      simp only [PhotonEnergy.density, action, hk, P, Q, zero_mul, mul_zero,
        add_right, scale_right]
      rw [symmetric (A + t • X) A, symmetric (A + t • X) X,
        symmetric (B + t • Y) B, symmetric (B + t • Y) Y]
      simp only [add_right, scale_right, symmetric X A, symmetric Y B,
        symmetric X k, symmetric Y k]
      ring
    rw [expansion]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (kdot P X + kdot Q Y)).const_add
      (density M g b d u v k A B)).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (density M g b d u v k X Y))
  change _ ↔ P = 0 ∧ Q = 0
  constructor
  · intro h
    exact ⟨nondegenerate P fun X => by
      simpa only [zero_right, add_zero] using (variation X 0).unique (h X 0),
      nondegenerate Q fun Y => by
      simpa only [zero_right, zero_add] using (variation 0 Y).unique (h 0 Y)⟩
  · rintro ⟨hp,hq⟩ X Y
    have hv := variation X Y
    rw [hp,hq,symmetric 0 X,symmetric 0 Y,zero_right,zero_right,add_zero] at hv
    exact hv

/-- A transverse light mode detects exactly the vanishing of the light
mass coefficient, even when the longitudinal sector is unstable. -/
theorem lightMode_iff_zero : lightMode M g b d u v ↔ u = 0 := by
  constructor
  · rintro ⟨p,A,B,i,j,hp,hf,hx⟩
    have ht := ((free_null_iff hp).mp hx).1
    have hi := congrFun ht i
    have hj := congrFun ht j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi hj
    apply (mul_eq_zero.mp (show u * (p i * A j - p j * A i) = 0 by
      linear_combination p i * hj - p j * hi)).resolve_right hf
  · rintro rfl
    let p : Vec := ![1,1,0,0]
    let A : Vec := ![0,0,1,0]
    have hp : ksq p = 0 := by norm_num [ksq_eq, p, vec4_2, vec4_3]
    have ht : kdot p A = 0 := by
      norm_num [kdot, p, A, Fin.sum_univ_four, vec4_2, vec4_3]
    refine ⟨p,A,0,0,2,hp,by norm_num [p, A, vec4_2],(free_null_iff hp).mpr ?_⟩
    simp [ht,zero_right]

/-- The criterion `lightMode_iff_zero` under the name used by the stability
results. It needs no energy floor and no condition on the heavy mass. -/
theorem massless_iff : lightMode M g b d u v ↔ u = 0 :=
  lightMode_iff_zero

/-- The floor fixes the derivative coefficients and the light mode fixes
the mass term. The heavy mass may have either sign or be zero. -/
theorem photon (floor : EnergyFloor (Set.range (energy M g b d u v)) L)
    (wave : lightMode M g b d u v) :
    MasslessPhoton (Real.sqrt u) ∧ Gauge M g b d u ∧ v = 0 := by
  have h := massless_iff.mp wave
  obtain ⟨hb, hd, hv, _, _⟩ := restrictions floor
  exact ⟨by simp [MasslessPhoton, h], (coefficients ..).mpr ⟨hb, hd, h⟩, hv⟩

/-- The two-derivative *part* and its error estimate already follow
without assuming a light wave. The zeroth-order part is u A. -/
theorem from_floor (floor : EnergyFloor (Set.range (energy M g b d u v)) L)
    (h : Band M E k) (J A : Vec) (sol : ∃ B, extremum M g b d u v k J A B) :
    VectorEquation (fun p X => leading p X + u • X) 1 (-1) (Real.sqrt u) ∧
    (∀ n : ℕ, |coefficient M g n| ≤ 1 / (M^2)^(n+1)) ∧
    HasSum (term M g k A) (J - (leading k A + u • A)) ∧
    ‖J - (leading k A + u • A)‖ ≤ g^2 * E^2 / (M^2 - E^2) * ‖leading k A‖ := by
  obtain ⟨_, _, _, hu, hg⟩ := restrictions floor
  rw [← (solved floor h.mass h.pole J A).mp sol, add_sub_add_right_eq_sub]
  refine ⟨?_, ?_, series h.pole g A, h.relative g A⟩
  · intro p X i
    rw [Real.sq_sqrt hu]
    rfl
  · intro n
    rw [coefficient_size]
    exact div_le_div_of_nonneg_right hg (by positivity)

/-- In any inertial frame in the causal-order model, the solved
two-field current has the Maxwell limit and the same relative bound.
The frame orbit comes from frame symmetry and causal locality with clock reciprocity. The energy
inequality is the energy bound on the specified trials, with an arbitrary lower bound. -/
theorem electromagnetic_limit {c : ℝ} {G : Subgroup (Equiv.Perm Events)}
    (frames : Causality.Relativity c G) {f : Equiv.Perm Events} (hf : f ∈ G)
    (floor : EnergyFloor (Set.range (energy M g b d u v)) L)
    (wave : lightMode M g b d u v) (h : Band M E k) (J A : Vec)
    (sol : ∃ B, extremum M g b d u v k J A B) :
    MasslessPhoton (Real.sqrt u) ∧ VectorEquation leading 1 (-1) 0 ∧
    Matches M g (contraction 1 0 0) ∧
    (∀ n : ℕ, |coefficient M g n| ≤ 1 / (M^2)^(n+1)) ∧
    HasSum (term M g k A) (J - leading k A) ∧
    ∃ Λ : Wigner.timeKeeping,
      (∀ p, Causality.toCoords (Causality.stretch c (f p)) =
        Causality.toCoords (Causality.stretch c (f 0)) +
        transport Λ (Causality.toCoords (Causality.stretch c p))) ∧
      (∃ B, extremum M g b d u v (transport Λ k) (transport Λ J) (transport Λ A) B) ∧
      ‖transport Λ J - leading (transport Λ k) (transport Λ A)‖ ≤
        g^2 * E^2 / (M^2 - E^2) * ‖leading (transport Λ k) (transport Λ A)‖ := by
  have hm := (photon floor wave).1
  have hu := massless_iff.mp wave
  obtain ⟨_, hc, hs, _⟩ := from_floor floor h J A sol
  rw [hu, zero_smul, add_zero] at hs
  refine ⟨hm, equation, (match_iff h.mass g 1 0 0).mpr (sub_zero _), hc, hs, ?_⟩
  have hj := (solved floor h.mass h.pole J A).mp sol
  rw [hu, zero_smul, add_zero] at hj
  obtain ⟨Λ, hΛ, he, herr⟩ := from_relativity frames hf h g A
  rw [hj] at he herr
  refine ⟨Λ, hΛ, ?_, herr⟩
  have hk : |ksq (transport Λ k)| < M^2 := by rw [virtuality]; exact h.pole
  apply (solved floor h.mass hk _ _).mpr
  rw [hu, zero_smul, add_zero, he]
end
end Theory.PhotonFromStability
