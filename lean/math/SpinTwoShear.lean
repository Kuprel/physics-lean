import math.SpinTwoEquation
import math.GravitySign

/-!
# Energy of a metric shear from the first-order spacetime density

Subtract the explicit divergence before reading off the velocity
dependence. This works at an event on an arbitrary smooth profile and
does not assign the time symbol a kinetic sign by convention. The
Hamiltonian is the Legendre transform of the resulting Lagrangian.
-/
namespace Theory.SpinTwoMode
noncomputable section
open Matrix Forces Curvature FirstOrderAction VariationalResponse
open GravitySign

/-- Removing the divergence moves the derivative from the connection
to the inverse metric density. -/
def bulk (κ : ℝ) (H : Table) (Γ : Coeff) :=
  SpinTwoSource.quadratic (smoothD 4) Γ κ (mode 1 flat) H -
    SpinTwoSource.scale κ • boundary (smoothD 4) Γ H

theorem parts (κ : ℝ) (H : Table) (Γ : Coeff) :
    bulk κ H Γ = SpinTwoSource.scale κ •
      (pair (mode 1 flat) (product Γ Γ) -
        ∑ d, pair (dMat (smoothD 4 d) H) (current Γ d)) := by
  rw [bulk, SpinTwoSource.quadratic, free, ← smul_sub, linear_current, pair_sum, boundary]
  simp only [derivative_pair, Finset.sum_add_distrib]
  congr 1
  abel

def atEvent (Γ : Coeff) (x : Vec) : Connection := fun d => (Γ d).map (ev x)

/-- First derivatives of the density at a single point. -/
def Jet (H : Table) (x k : Vec) (h : Field) : Prop :=
  ∀ d, (dMat (smoothD 4 d) H).map (ev x) = (-k d) • density h

theorem current_at (Γ : Coeff) (x : Vec) (d : Fin 4) :
    (current Γ d).map (ev x) = current (atEvent Γ x) d := by
  ext i j
  by_cases hd : d = j <;> simp [current, atEvent, hd, map_sum]

/-- Neither the acceleration of the mode nor any derivative of the
independent connection survives in the bulk kinetic term. -/
theorem bulk_at (κ : ℝ) {H : Table} (Γ : Coeff) {x k : Vec} {h : Field}
    (hj : Jet H x k h) :
    ev x (bulk κ H Γ) = SpinTwoSource.scale κ * action k h (atEvent Γ x) := by
  have he : (∑ d, ev x (pair (dMat (smoothD 4 d) H) (current Γ d))) =
      -mixed k h (atEvent Γ x) := by
    rw [mixed, linearRicci, pair_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pair_at, hj d, current_at, pair_smul, pair_comm (density h) (_ • _),
      pair_smul, pair_comm (current _ _), neg_mul]
  rw [parts, map_smul, smul_eq_mul, map_sub, map_sum, he, pair_at,
    mode_at, map_one, one_smul, product_at, sub_neg_eq_add, add_comm, action]
  rfl

def profile (x k : Vec) (h : Field) :=
  mode (sine (-k) (k ⬝ᵥ x)) (density h)

theorem profile_jet (x k : Vec) (h : Field) : Jet (profile x k h) x k h := by
  intro d
  ext i j
  simp only [profile, mode, dMat_apply, Matrix.map_apply, of_apply, Derivation.map_smul,
    map_smul, sine_derivative, phase, neg_dotProduct, neg_add_cancel, Real.cos_zero,
    mul_one, Pi.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- With this sign, −k₀ h is the positive time derivative h. -/
def clock : Vec := ![-1,0,0,0]

theorem shear_sym (v : ℝ) : Sym (shear v) := by
  intro i j
  simp [shear, and_comm, or_comm]

theorem velocity (x : Vec) (v : ℝ) :
    (dMat (smoothD 4 0) (profile x clock (shear v))).map (ev x) = density (shear v) ∧
    ∀ d, d ≠ 0 → (dMat (smoothD 4 d) (profile x clock (shear v))).map (ev x) = 0 := by
  constructor
  · rw [profile_jet x clock (shear v) 0]
    simp [clock]
  · intro d hd
    rw [profile_jet x clock (shear v) d]
    fin_cases d <;> simp_all [clock, vec4_2, vec4_3]

theorem shear_form (v : ℝ) : FierzPauli.free clock (shear v) = -v^2 := by
  simp [FierzPauli.free, FierzPauli.form, clock, shear, Reciprocity.pair, ksq,
    contract, kdot, tr, contract2, sgn, Fin.sum_univ_four, vec4_2, vec4_3]
  ring

theorem kinetic_of_jet (κ v : ℝ) {x : Vec} {H : Table} {Γ : Coeff}
    (hj : Jet H x clock (shear v)) (hc : Stationary clock (shear v) (atEvent Γ x)) :
    ev x (bulk κ H Γ) = v^2 / (4*κ) := by
  rw [bulk_at κ Γ hj, hc.reduced (shear_sym v), shear_form, SpinTwoSource.scale]
  simp only [_root_.mul_inv_rev, div_eq_mul_inv]
  ring

def liftConnection (C : Connection) : Coeff := fun d => mode 1 (C d)

theorem at_lift (C : Connection) (x : Vec) : atEvent (liftConnection C) x = C := by
  funext d
  rw [atEvent, liftConnection, mode_at, map_one, one_smul]

/-- Varying the connection by constant fields supplies all possible values
of its variation at the event. -/
def LocalStationary (κ : ℝ) (H : Table) (Γ : Coeff) (x : Vec) : Prop :=
  TorsionFree (atEvent Γ x) ∧ ∀ P : Connection, TorsionFree P →
    HasDerivAt (fun t : ℝ => ev x (bulk κ H (Γ + t • liftConnection P))) 0 0

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem local_stationary_iff {κ : ℝ} (hκ : κ ≠ 0) {H : Table} (Γ : Coeff)
    {x k : Vec} {h : Field} (hj : Jet H x k h) :
    LocalStationary κ H Γ x ↔ Stationary k h (atEvent Γ x) := by
  have hs (t : ℝ) (P : Connection) :
      atEvent (Γ + t • liftConnection P) x = atEvent Γ x + t • P := by
    funext d
    ext i j
    simp [atEvent, liftConnection, mode]
  rw [← stationary_iff hκ k h (atEvent Γ x) x]
  simp only [LocalStationary, bulk_at κ _ hj, hs, physical_eq]

/-- The spatially homogeneous shear evaluated at zero displacement,
with the compatible stationary connection. -/
def shearLag (κ v : ℝ) :=
  ev 0 (bulk κ (profile 0 clock (shear v)) (liftConnection (connection clock (shear v))))

theorem lagrangian_eq (κ v : ℝ) : shearLag κ v = v^2 / (4*κ) := by
  apply kinetic_of_jet κ v (profile_jet 0 clock (shear v))
  rw [at_lift]
  exact stationary clock (shear_sym v)

theorem momentum (κ v : ℝ) : HasDerivAt (shearLag κ) (v / (2*κ)) v := by
  rw [funext (lagrangian_eq κ)]
  convert! ((hasDerivAt_id' v).pow 2).div_const (4*κ) using 1
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  norm_num
  ring

def energy (κ v : ℝ) := v * deriv (shearLag κ) v - shearLag κ v

theorem shear_energy_eq (κ v : ℝ) : energy κ v = v^2 / (4*κ) := by
  rw [energy, (momentum κ v).deriv, lagrangian_eq]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- Any family of smooth shear profiles with the same velocities and
stationary independent connections has the same Legendre energy. -/
theorem local_energy_eq {κ : ℝ} (hκ : κ ≠ 0) {x : Vec}
    {H : ℝ → Table} {Γ : ℝ → Coeff}
    (hj : ∀ v, Jet (H v) x clock (shear v))
    (hc : ∀ v, LocalStationary κ (H v) (Γ v) x) (v : ℝ) :
    let L := fun u => ev x (bulk κ (H u) (Γ u))
    v * deriv L v - L v = v^2 / (4*κ) := by
  have he : (fun u => ev x (bulk κ (H u) (Γ u))) = shearLag κ := by
    funext u
    rw [lagrangian_eq]
    exact kinetic_of_jet κ u (hj u) ((local_stationary_iff hκ _ (hj u)).mp (hc u))
  dsimp only
  rw [he, show ev x (bulk κ (H v) (Γ v)) = shearLag κ v from congrFun he v]
  exact shear_energy_eq κ v

/-- Identify the energy used in the static response argument, including
its coefficient relative to the matter coupling. -/
theorem energy_eq_kinetic (κ : ℝ) :
    energy κ = let a := (4*κ)⁻¹; kinetic a (-a) a (-a) a := by
  funext v
  rw [shear_energy_eq, shear_energy, div_eq_mul_inv, mul_comm]

/-- The static contraction for a stationary sourced mode. Both the factor
of two in the field equation and reciprocity come from the action. -/
theorem static_weight {κ m₁ : ℝ} (hκ : κ ≠ 0) {k x : Vec} {h : Field} {C : Connection}
    (hh : Sym h) (ht : k 0 = 0) (he : Extremum κ k (staticStress m₁) h C x) (m₂ : ℝ) :
    ksq k * Reciprocity.pair (staticStress m₂) h = κ * m₁ * m₂ := by
  have hf := ((equation hκ hh (Links.static_stress_symmetric m₁) x).mp he).2
  have hs (i j : Fin 4) : candidate 1 (-1) 1 (-1) 1 k h i j =
      staticStress (2*κ*m₁) i j := by
    rw [hf]
    fin_cases i <;> fin_cases j <;> simp [staticStress, vec4_2, vec4_3]
  have hw := Links.newton_weight_from_weak_field_equation 1 (-1) 1 (-1) 1
    einstein_passes.1 (Reciprocity.gauge_of_reciprocal einstein_passes.1 reciprocal)
    _ m₂ k h ht hs
  rw [one_mul, static_spin_two] at hw
  rw [Reciprocity.pair, hw]
  ring
end
end Theory.SpinTwoMode

namespace Theory.SpinTwoMode
noncomputable section
open Matrix Forces Curvature FirstOrderAction VariationalResponse
open GravitySign

theorem energy_floor_iff {κ : ℝ} (hκ : κ ≠ 0) :
    (∃ E, PremiseLinks.EnergyFloor (Set.range (energy κ)) E) ↔ 0 < κ := by
  rw [energy_eq_kinetic, bounded_iff, inv_nonneg]
  constructor
  · intro h
    exact lt_of_le_of_ne (by linarith) (Ne.symm hκ)
  · intro h
    positivity

theorem attraction {κ m₁ m₂ : ℝ} (hκ : κ ≠ 0) {k x : Vec} {h : Field} {C : Connection}
    (hh : Sym h) (ht : k 0 = 0) (hk : 0 < ksq k)
    (he : Extremum κ k (staticStress m₁) h C x)
    (floor : ∃ E, PremiseLinks.EnergyFloor (Set.range (energy κ)) E)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    -Reciprocity.pair (staticStress m₂) h < 0 := by
  have hp := (energy_floor_iff hκ).mp floor
  apply neg_neg_of_pos
  apply pos_of_mul_pos_right _ hk.le
  rw [static_weight hκ hh ht he]
  positivity
end
end Theory.SpinTwoMode
