import math.DiagonalTimeEdge
import math.SingletDynamics

/-!
# Positive energy in each oscillator completion

Every alternating polynomial contains the sea determinant. Its
support excludes levels below the sea degree. This statement passes
to the completion by continuity of each coordinate. Neither the
unitary dictionary nor a comparison of responses is used here.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open CompletedFock ClosedImage MvPolynomial
open scoped Pointwise

variable {n : ℕ}

theorem support_floor {p : Poly (Fin n)} (hp : Alternating p)
    {s : Fin n →₀ ℕ} (hs : s ∈ p.support) : ground n ≤ s.degree := by
  obtain ⟨q,rfl⟩ := sea_dvd hp
  obtain ⟨u,hu,v,_,rfl⟩ := Finset.mem_add.mp (support_mul (sea n) q hs)
  have h : u.degree = ground n := by
    by_contra e
    exact (mem_support_iff.mp hu) ((sea_homogeneous n).coeff_eq_zero e)
  rw [map_add, h]
  exact Nat.le_add_right _ _

theorem below_sea (x : ParticleSpace n) {s : Fin n →₀ ℕ} (hs : s.degree < ground n) :
    x.val s = 0 := by
  let L := lp.evalCLM ℂ (fun _ : Fin n →₀ ℕ => ℂ) 2 s
  have c : Continuous (fun x : ParticleSpace n => x.val s) :=
    L.continuous.comp continuous_subtype_val
  refine (particle_dense n).induction_on x (isClosed_eq c continuous_const) ?_
  intro p
  have e : coeff s p.val = 0 := by
    by_contra ne
    exact hs.not_ge (support_floor p.property.1 (mem_support_iff.mpr ne))
  change unitFactor n * (embed p.val s) = 0
  rw [amplitude, e, mul_zero, mul_zero]

theorem matrix_spectral (n : ℕ) : TimeEdge.Admissible (matrixFlow n) := by
  apply TimeEdge.of_diagonal (spectrum (Entry n) 0) (space (matrixIn n)).subtypeₗᵢ
    (fun _ _ => rfl)
  intro _ j _
  simp [spectrum]

theorem particle_spectral (n : ℕ) : TimeEdge.Admissible (particleFlow n) := by
  apply TimeEdge.of_diagonal (spectrum (Fin n) (ground n)) (space (particleIn n)).subtypeₗᵢ
    (fun _ _ => rfl)
  intro x j hj
  have d : ground n ≤ j.degree := le_of_not_gt fun h => hj (below_sea x h)
  exact sub_nonneg.mpr (Nat.cast_le.mpr d)

end
end Theory.MatrixOscillator
