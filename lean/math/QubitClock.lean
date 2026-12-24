import math.IrregularClock
import math.QuantumOperations
import math.Qubit

/-!
# Separating stationarity and measurability on the same qubit

Both examples use all density matrices and effects, and reversible
unitary changes. Only the choice of time dependence changes.
-/
namespace Theory.QubitClock
open Matrix Clock QuantumOperations StateAutomorphisms StateEffects KadisonWigner
  ModelOperations Qubit Real
open scoped ComplexOrder
noncomputable section

def rotation (θ : ℝ) : (family 2).changesˣ where
  val := ⟨turn (U θ), U θ, U_unitary θ, rfl⟩
  inv := ⟨turn (U (-θ)), U (-θ), U_unitary (-θ), rfl⟩
  val_inv := by
    apply Subtype.ext
    refine LinearMap.ext fun x => Subtype.ext ?_
    change conjN (U θ) (conjN (U (-θ)) x.val) = x.val
    rw [← conjN_mul, ← U_add, add_neg_cancel, U_zero, conjN_one]
  inv_val := by
    apply Subtype.ext
    refine LinearMap.ext fun x => Subtype.ext ?_
    change conjN (U (-θ)) (conjN (U θ) x.val) = x.val
    rw [← conjN_mul, ← U_add, neg_add_cancel, U_zero, conjN_one]

def path (φ : ℝ → ℝ) (t : ℝ) := rotation (φ t)

theorem elapsed (φ : ℝ → ℝ) (a b : ℝ) :
    interval (path φ) a b = rotation (φ b - φ a) := by
  apply Units.ext
  apply Subtype.ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  change conjN (U (φ b)) (conjN (U (-(φ a))) x.val) = conjN (U (φ b - φ a)) x.val
  rw [← conjN_mul, ← U_add, sub_eq_add_neg]

theorem stationary (f : ℝ →ₗ[ℚ] ℝ) :
    ∀ i j t e, readings (path f) i t e = readings (path f) j t e := by
  intro i j t e
  simp only [readings, elapsed, map_add, add_sub_add_right_eq_sub]

theorem plus_density : ρ 1 0 0 ∈ densities (Fin 2) :=
  ⟨(ρ_posSemidef_iff _ _ _).mpr (by norm_num), ρ_trace _ _ _⟩

def plus : (family 2).states :=
  ⟨⟨ρ 1 0 0, QuantumCone.hermitian_mem_span (ρ_isHermitian _ _ _)⟩, plus_density⟩

def test : (family 2).effects :=
  ⟨(odds (ρ 1 0 0)).comp (Submodule.subtype _), fun _ hx =>
    StateEffects.valid ⟨plus_density.1, complement_density plus_density⟩ hx⟩

/-- Prepare the +x state and repeat its binary test after the interval. -/
theorem probability (φ : ℝ → ℝ) (a b : ℝ) :
    test.val (operator (family 2) (interval (path φ) a b) plus.val) =
      (1 + cos (φ b - φ a)) / 2 := by
  rw [elapsed]
  change (ρ 1 0 0 * (U (φ b - φ a) * ρ 1 0 0 * (U (φ b - φ a))ᴴ)).trace.re = _
  rw [U_rotates, born_rule, Complex.ofReal_re]
  ring

theorem regular {φ : ℝ → ℝ} (cont : Continuous φ) :
    ∀ x ∈ (family 2).states, ∀ e ∈ (family 2).effects,
      Continuous fun t => e (operator (family 2) (interval (path φ) 0 t) x) := by
  have unit : Continuous U := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop
  intro x hx e he
  let C := chart (Equiv.refl (Fin 2))
  have hc : Identifies (family 2) C := identifies_chart _
  obtain ⟨A, _, read⟩ := hc.effect e he
  have ht := unit.comp (cont.sub (continuous_const (y := φ 0)))
  change Continuous fun t => U (φ t - φ 0) at ht
  suffices h : Continuous (fun t =>
      (A * (U (φ t - φ 0) * x.val * (U (φ t - φ 0))ᴴ)).trace.re) by
    apply h.congr
    intro t
    rw [read _ (moves _ (allowed _ _) hx), elapsed]
    rfl
  fun_prop

/-- All readings of an additive rotation are measurable in time exactly when its phase is linear. -/
theorem measurable_iff (f : ℝ →ₗ[ℚ] ℝ) :
    (∀ x ∈ (family 2).states, ∀ e ∈ (family 2).effects,
      Measurable fun t => e (operator (family 2) (interval (path f) 0 t) x)) ↔
        ∀ x, f x = x * f 1 := by
  constructor
  · intro m
    apply (fringe_iff f).mp
    have h := m plus.val plus.property test.val test.property
    simp only [probability, map_zero, sub_zero] at h
    exact h
  · intro h x hx e he
    have cont : Continuous (fun t => f t) := by
      rw [show (fun t => f t) = (fun t => t * f 1) from funext h]
      fun_prop
    exact (regular cont x hx e he).measurable

/-- Quadratic phase is continuous, but shifting [0,1] by half a unit
reverses the yes/no probability. -/
theorem accelerating :
    ¬ ∀ i j t e, readings (path (fun t => π*t^2)) i t e =
      readings (path (fun t => π*t^2)) j t e := by
  intro h
  have bad := h 0 (1/2) (0,1) (plus,test)
  simp only [readings, probability] at bad
  rw [show π*(1+0)^2 - π*(0+0)^2 = π by ring,
    show π*(1+1/2)^2 - π*(0+1/2)^2 = 2*π by ring, cos_pi, cos_two_pi] at bad
  norm_num at bad

end
end Theory.QubitClock
