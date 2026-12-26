import math.D3Strength
import math.DropletReadout
import math.DropletStrong

/-!
# Recovering projected giant transitions from the scalar field

Build the particle states directly from the centered columns in
the signed expansion. The conjugate orientation has a vector limit
on an incoming giant. The limit lies on one smaller projected column.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
open Real (pi)

variable {N k q : ℕ} [NeZero N]

def giant (N k : ℕ) [NeZero N] (h : k ≤ N) :=
  particleVector N (solve N (physical N k h))

def quantum (N q : ℕ) [NeZero N] :=
  particleVector N (insert q ⟨sea N,sea_mem N⟩)

theorem giant_boundary (h : k ≤ N) : unitary N (boundary N k h) = giant N k h := by
  rw [boundary,← physical_image,unitary_apply,identify,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

theorem quantum_light (N q : ℕ) [NeZero N] : unitary N (light N q) = quantum N q := by
  rw [light,unitary_apply,quantum]
  apply congrArg (particleVector N)
  apply Subtype.ext
  rw [correspondence_apply]
  exact congrArg (· * sea N) (restrict_power N q)

theorem giant_drop (h : k ≤ N) (d : q ≤ k) (u : 0 < q) :
    erase q (solve N (physical N k h)) =
      amplitude N k q • solve N (physical N (k-q) (by omega)) := by
  apply Subtype.ext
  change MatrixOscillator.lower id q (particlePower N q) (expand N (physical N k h).val) =
    amplitude N k q • expand N (physical N (k-q) _).val
  rw [← annihilate_formula q (physical N k h).property,transition h d u,map_smul]

theorem emission_vector (h : k ≤ N) (d : q ≤ k) (u : 0 < q) :
    Tendsto (fun y => mode N q false y (giant N k h)) atTop
      (𝓝 (amplitude N k q • giant N (k-q) (by omega))) := by
  have e := strong (solve N (physical N k h)) q false
  simp only [Droplet.Multipole.move,Bool.false_eq_true,ite_false,giant_drop h d u,map_smul] at e
  exact e

theorem trace_insert (f : singlets N) (q : ℕ) :
    unitary N (matrixVector N (withTrace q f)) =
      particleVector N (insert q (correspondence N f)) := by
  rw [unitary_apply]
  apply congrArg (particleVector N)
  apply Subtype.ext
  change radial (matrixPower N q * f.val) = particlePower N q * radial f.val
  rw [radial_mul,restrict_power]

theorem incoming (j : ℕ) (h : j ≤ N) (q : ℕ) :
    Tendsto (fun y => mode N q true y (giant N j h)) atTop
      (𝓝 (unitary N (insertion N j q h))) := by
  rw [insertion,trace_insert,← giant_boundary,boundary,unitary_apply]
  exact strong _ _ true

def measured (N k q : ℕ) [NeZero N] (h : k ≤ N) (y : ℝ) : ℂ :=
  conj (reading (sample N (Droplet.particleBulk N) (giant N k h)
    (giant N (k-q) (by omega))) q y) / (pi:ℂ)

theorem measured_eq (h : k ≤ N) (q : ℕ) {y : ℝ} (hy : 0 < y) :
    measured N k q h y =
      ⟪mode N q true y (giant N (k-q) (by omega)),giant N k h⟫_ℂ := by
  rw [measured,particle_reading q hy,map_mul,Complex.conj_ofReal,inner_conj_symm,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rfl

theorem far_field (h : k ≤ N) (q : ℕ) :
    Tendsto (measured N k q h) atTop
      (𝓝 ⟪insertion N (k-q) q (by omega),boundary N k h⟫_ℂ) := by
  rw [← (unitary N).inner_map_map,giant_boundary]
  refine ((incoming (k-q) (by omega : k-q ≤ N) q).inner tendsto_const_nhds).congr' ?_
  exact (eventually_gt_atTop 0).mono fun _ hy => (measured_eq h q hy).symm

end
end Theory.Giant.Sea
