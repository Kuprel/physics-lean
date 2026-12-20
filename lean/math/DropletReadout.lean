import math.DropletInstrument
import math.DropletPairs

/-!
# Extracting the bounded measurement from the bulk

The characterization uses only the bulk field, never its plane
limit. All matrix elements are available in the physical coordinates
at a single positive height.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MatrixOscillator Real
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n] {y : ℝ}

theorem particle_reading (k : ℕ) (hy : 0 < y) (u v : ParticleSpace n) :
    reading (sample n (particleBulk n) u v) k y =
      (π:ℂ) * ⟪u,instrument (particleOccupation n) k y v⟫_ℂ :=
  measure n (continuous_particle n) (fun z => (particle_valid n z).contraction)
    u v (pair_integrable u v) k hy

theorem matrix_reading (k : ℕ) (hy : 0 < y) (u v : MatrixSpace n) :
    reading (sample n (matrixBulk n) u v) k y =
      (π:ℂ) * ⟪unitary n u,instrument (particleOccupation n) k y (unitary n v)⟫_ℂ := by
  have e : sample n (matrixBulk n) u v =
      sample n (particleBulk n) (unitary n u) (unitary n v) := by
    funext a b t
    rw [sample,sample,← bulk_match,LinearIsometryEquiv.inner_map_map]
  rw [e,particle_reading k hy]

theorem unique (k : ℕ) (hy : 0 < y) (T : ParticleSpace n →L[ℂ] ParticleSpace n) :
    (∀ u v, reading (sample n (particleBulk n) u v) k y = (π:ℂ) * ⟪u,T v⟫_ℂ) ↔
    T = instrument (particleOccupation n) k y := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pi_ne_zero)
      ((h u v).symm.trans (particle_reading k hy u v))
  · rintro rfl
    exact particle_reading k hy

end
end Theory.Droplet.Multipole
