import FromAxioms.EinsteinChange

/-!
# A trace-free matter source in four dimensions

Take irrotational null dust with multiplier ρ and phase φ. The metric
equation uses the trace-free part of its Hilbert stress. This is a choice
of gravitational coupling. The two matter equations are the null constraint
and conservation of the current ρ dφ. The bare Lagrangian may have any
constant term b. All three equations are covariant on chart overlaps.
-/
namespace FromAxioms.VacuumSource
noncomputable section
open Matrix Curvature CoordinateChange

abbrev Tensor (A : Type*) := Matrix (Fin 4) (Fin 4) A

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
variable (δ : Fin 4 → Derivation ℝ A A) (g h : Tensor A) (φ ρ : A)

def square : Tensor A := fun i j => δ i φ * δ j φ

/-- The inverse metric is h. Its contraction with dφ ⊗ dφ is X. -/
def kinetic := (h * square δ φ).trace

def lagrangian (b : ℝ) : A :=
  algebraMap ℝ A b - (1/2 : ℝ) • (ρ * kinetic δ h φ)

def stress (b : ℝ) : Tensor A :=
  ρ • square δ φ + lagrangian δ h φ ρ b • g

def project (T : Tensor A) := T - ((1/4 : ℝ) • (h * T).trace) • g

/-- Exact inverse-metric increment of L. The coefficient of the volume
variation is −tr(Bg)/2. Together these give −tr(BT)/2 per unit volume. -/
theorem metric_variation (b : ℝ) (P : Tensor A) :
    2 * (lagrangian δ (h+P) φ ρ b - lagrangian δ h φ ρ b) -
      (P*g).trace * lagrangian δ h φ ρ b = -(P * stress δ g h φ ρ b).trace := by
  rw [stress, mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul]
  simp only [lagrangian, kinetic, add_mul, trace_add, mul_add, smul_add]
  rw [show (2 : A) = algebraMap ℝ A 2 from (map_ofNat _ 2).symm]
  simp only [← Algebra.smul_def, smul_sub, smul_add, smul_smul]
  norm_num
  ring

theorem shift (b c : ℝ) :
    lagrangian δ h φ ρ (b+c) = lagrangian δ h φ ρ b + algebraMap ℝ A c ∧
    stress δ g h φ ρ (b+c) = stress δ g h φ ρ b + c • g := by
  have e : lagrangian δ h φ ρ (b+c) = lagrangian δ h φ ρ b + algebraMap ℝ A c := by
    rw [lagrangian, lagrangian, map_add]
    ring
  exact ⟨e, by rw [stress, stress, e, add_smul, algebraMap_smul, add_assoc]⟩

theorem project_add (hi : g*h = 1) (T : Tensor A) (a : A) :
    project g h (T + a • g) = project g h T := by
  have e : (1/4 : ℝ) • (a * (4 : A)) = a := by
    rw [mul_comm, ← map_ofNat (algebraMap ℝ A) 4, ← Algebra.smul_def, smul_smul]
    norm_num
  rw [project, project, mul_add, Matrix.mul_smul, inverse_left g h hi, trace_add,
    trace_smul, smul_eq_mul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_add, e, add_smul]
  abel

theorem on_shell (hi : g*h = 1) (hx : kinetic δ h φ = 0) (b : ℝ) :
    project g h (stress δ g h φ ρ b) = ρ • square δ φ := by
  rw [stress, project_add g h hi, project, Matrix.mul_smul, trace_smul,
    show (h * square δ φ).trace = 0 from hx, smul_zero, smul_zero, zero_smul, sub_zero]

/-- The covariant derivative of a one-form, in derivative-first order. -/
def covectorD (Γ : Fin 4 → Tensor A) (p : Fin 4 → A) : Tensor A :=
  fun i j => δ i (p j) - ∑ k, Γ i k j * p k

def current (i : Fin 4) := ρ * δ i φ

def continuity :=
  (h * covectorD δ (leviCivita δ g h) (current δ φ ρ)).trace = 0

structure Equations (Λ κ b : ℝ) : Prop where
  symmetric : gᵀ = g
  inverse : g*h = 1
  null : kinetic δ h φ = 0
  flow : continuity δ g h φ ρ
  gravity : einstein δ (leviCivita δ g h) g h + Λ • g =
    κ • project g h (stress δ g h φ ρ b)

/-- Even the space of solutions, including the matter fields, is unchanged. -/
theorem shift_iff (Λ κ b c : ℝ) :
    Equations δ g h φ ρ Λ κ (b+c) ↔ Equations δ g h φ ρ Λ κ b := by
  constructor <;> intro E <;>
    refine ⟨E.symmetric, E.inverse, E.null, E.flow, ?_⟩ <;>
    rw [E.gravity, on_shell δ g h φ ρ E.inverse E.null, on_shell δ g h φ ρ E.inverse E.null]

section Change

variable {δ} {D : Fin 4 → Derivation ℝ B B} (C : Overlap δ D)

theorem contraction (T : Tensor A) :
    (C.high h * C.low T).trace = C.pull (h*T).trace := by
  have e : C.Kᵀ * C.Jᵀ = 1 := by
    rw [← transpose_mul, show C.J * C.K = 1 from C.inv, transpose_one]
  rw [Overlap.high, Overlap.low, ← mul_assoc, ← mul_assoc, mul_assoc _ C.Kᵀ, e,
    mul_one, mul_assoc C.K, C.trace_cancel, ← map_mul]
  simp only [trace, diag_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, map_sum]

theorem square_change : square D (C.pull φ) = C.low (square δ φ) := by
  ext i j
  simp only [square, C.chain, Overlap.low, Matrix.mul_apply, transpose_apply,
    AlgHom.mapMatrix_apply, Matrix.map_apply, map_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The derivative of the Jacobian cancels against the inhomogeneous
connection term. This is needed for the matter equation. -/
theorem covector_change (Γ : Fin 4 → Tensor A) (p : Fin 4 → A) (P : Fin 4 → B)
    (hp : ∀ j, P j = ∑ a, C.J a j * C.pull (p a)) :
    covectorD D (C.change Γ) P = C.low (covectorD δ Γ p) := by
  ext i j
  have corr :
      (∑ k, C.change Γ i k j * P k) =
        ∑ a, (D i (C.J a j) + (C.along Γ i * C.J) a j) * C.pull (p a) := by
    conv_rhs => enter [2,a]; rw [← dMat_apply, ← Matrix.add_apply, ← C.intertwine]
    simp only [hp, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [covectorD, corr, hp, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  have main :
      C.low (covectorD δ Γ p) i j =
        (∑ a, C.J a j * D i (C.pull (p a))) -
        ∑ a, (C.along Γ i * C.J) a j * C.pull (p a) := by
    simp only [Overlap.low, Matrix.mul_apply, transpose_apply, AlgHom.mapMatrix_apply,
      Matrix.map_apply, covectorD, map_sub, map_sum, map_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib, C.chain, Overlap.along, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [main]
  simp_rw [mul_comm (C.pull (p _)) (D i _)]
  abel

theorem covariance {Λ κ b : ℝ} (E : Equations δ g h φ ρ Λ κ b) :
    Equations D (C.low g) (C.high h) (C.pull φ) (C.pull ρ) Λ κ b := by
  have hi := C.inverse E.inverse
  have hx : kinetic D (C.high h) (C.pull φ) = 0 := by
    rw [kinetic, square_change φ C, contraction h C, ← kinetic, E.null, map_zero]
  refine ⟨C.symmetric E.symmetric, hi, hx, ?_, ?_⟩
  · have hp (j) : current D (C.pull φ) (C.pull ρ) j =
        ∑ a, C.J a j * C.pull (current δ φ ρ a) := by
      simp only [current, C.chain, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hf := E.flow
    unfold continuity at hf
    rw [continuity, C.connection E.symmetric E.inverse, covector_change C _ _ _ hp,
      contraction h C, hf, map_zero]
  · have eg := E.gravity
    rw [on_shell δ g h φ ρ E.inverse E.null] at eg
    rw [C.metric_einstein E.symmetric E.inverse, on_shell D _ _ _ _ hi hx, square_change φ C]
    have scale (T : Tensor A) : C.pull.mapMatrix (ρ • T) = C.pull ρ • C.pull.mapMatrix T := by
      ext i j
      exact map_mul C.pull ρ (T i j)
    rw [eq_sub_of_add_eq eg, Overlap.low, Overlap.low, Overlap.low, map_sub, map_smul,
      scale, map_smul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, sub_add_cancel]

end Change
end
end FromAxioms.VacuumSource
