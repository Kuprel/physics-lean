import math.ScalarSector
import math.TowerSeparation

/-!
# The uncut scalar sector misses the finite-rank spectrum

The eigenspace comparison uses the actual restriction of the time
flow to the kernel of the simultaneous generator. The conclusion
rules out even a time-preserving isometry into the matrix model.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open EnergyMultiplicities MatrixOscillator MatrixOscillator.TraceBasis
open DiagonalEnergy Module Real

def unrestricted (_ : Label) := True
abbrev Protected := sector unrestricted
def protectedTime := sectorFlow unrestricted

theorem protected_iff (v : Fock) :
    v ∈ Protected ↔ (v,0) ∈ (Stone.generator corotate).graph := by
  rw [sector_iff]
  simp [unrestricted]

def allModes : ℕ ↪ Label := ⟨primary,primary_injective⟩

theorem all_cover : Covers (P := unrestricted) allModes := fun _ =>
  ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩

def fromFree : Space Uncut ≃ₗᵢ[ℂ] Protected := unitaryFor allModes all_cover

theorem free_time (t : ℝ) (x : Space Uncut) :
    fromFree (tower.U t x) = protectedTime.U t (fromFree x) :=
  sector_time allModes all_cover frequency primary_energy t x

theorem free_vacuum : fromFree (BosonLevels.basis 0) = vacuum unrestricted :=
  sector_vacuum allModes all_cover

variable {n p : ℕ} [NeZero n]

theorem early (h : p ≤ n) :
    finrank ℂ (level protectedTime p) = finrank ℂ (level (matrixFlow n) p) := by
  rw [← same_dimension fromFree free_time,below h,matrix_count]

theorem excess (n : ℕ) [NeZero n] :
    finrank ℂ (level protectedTime (↑(n+1:ℕ):ℝ)) =
      finrank ℂ (level (matrixFlow n) (↑(n+1:ℕ):ℝ)) + 1 := by
  rw [← same_dimension fromFree free_time,mismatch]

theorem discrepancy (U : Protected →ₗᵢ[ℂ] MatrixSpace n) :
    ∃ x ∈ level protectedTime (↑(n+1:ℕ):ℝ), ‖x‖ = 1 ∧ ∃ t ∈ Set.Icc (0:ℝ) (2*π),
      ‖U (protectedTime.U t x) - (matrixFlow n).U t (U x)‖^2 = 2 :=
  intertwining_error U (full_turn total_states state_level) (n+1)
    (by rw [excess]; omega)

theorem no_intertwiner (n : ℕ) [NeZero n] :
    ¬ ∃ U : Protected →ₗᵢ[ℂ] MatrixSpace n,
      ∀ t x, U (protectedTime.U t x) = (matrixFlow n).U t (U x) := by
  rintro ⟨U,h⟩
  obtain ⟨x,_,_,t,_,e⟩ := discrepancy U
  rw [h,sub_self,norm_zero] at e
  norm_num at e

end
end Theory.KaluzaKlein
