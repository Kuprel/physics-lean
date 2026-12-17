import FromAxioms.NullGeneratorIdentity
import FromAxioms.NullCanonicalEnergy

/-!
# The canonical pairing for the actual modular orbit

Use the same vacuum-subtracted, point-split insertions for the
full line and the right half. On the coherent domain the full integral
agrees with the boost matrix element to first order. The one-sided
charge localizes its integrand before integration.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

variable {C : Cut}

/-- Before restricting to the right of the moving cut, pair the
null momentum with the modular translate of the field. -/
def pairing (x : Space C) (ℏ m : ℝ) (z : ℂ) (A t s : ℝ) :=
  (1/ℏ) * ∫ p : Plane, ∫ u, orbit x (Disk.region z A) ℏ m t (Disk.point p) u s

namespace Core

variable (v : Core) (C : Cut) (ℏ m : ℝ) (z : ℂ) (A t : ℝ)

theorem almost_shift :
    ∀ᵐ p ∂(volume : Measure Plane), ∀ᶠ n in atTop, ∀ q ∈ window (Disk.point p) n,
      ((Disk.region z A).moveBy C t).height q = C.height q +
        residue C ((Disk.region z A).moveBy C t) p := by
  have h : ∀ᵐ y ∂(volume : Measure ℂ), y ∈ Disk.disk z A → y ∈ interior (Disk.disk z A) :=
    (ae_restrict_iff' measurableSet_closedBall).mp (ae_interior z A)
  filter_upwards [Disk.point_preserves.quasiMeasurePreserving.ae h] with p hp
  rw [residue,Disk.moved,add_sub_cancel_left]
  by_cases i : Disk.point p ∈ Disk.disk z A
  · rw [indicator_of_mem i]
    exact inside C z A (hp i) t
  rw [indicator_of_notMem i]
  exact outside C z A i t

theorem contraction_real (p : Plane) (b s : ℝ) :
    v.contraction v ℏ p b s =
      ↑(∫ u, first (state C v) ℏ (Disk.point p) u (zoom b u s)) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [first_eq,ofReal_mul,solution,derivative,differentiated,symbol]
  have e : ((Disk.point p).re,(Disk.point p).im) = p := rfl
  rw [e]
  simp only [← add_conj]
  ring

theorem physical (s : ℝ) :
    ↑(pairing (state C v) ℏ m z A t s) =
      v.full v C ((Disk.region z A).moveBy C t) ℏ s := by
  have n : ⟪state C v,state C v⟫_ℂ = 1 := by
    rw [state,inner_self_eq_norm_sq_to_K,C.coherent_norm]
    simp
  rw [full,n,pairing,ofReal_mul,ofReal_div,ofReal_one,← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [almost_shift C z A t] with p hp
  rw [v.contraction_real C ℏ]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  exact orbit_eq _ m t _ (v.smooth C ℏ _) hp u s

/-- The derivative of the full canonical pairing of the measured
fields is the vacuum modular Hamiltonian in the same state. -/
theorem physical_generator {ℏ : ℝ} (h : 0 < ℏ) :
    HasDerivAt (fun s => (pairing (state C v) ℏ m z A t s : ℂ))
      (I * deriv (fun s =>
        ⟪state C v,((Disk.region z A).motion C m).about t s (state C v)⟫_ℂ) 0) 0 := by
  simp only [v.physical C ℏ m z A t]
  exact v.generator_identity v C h _ m t

end Core

end
end FromAxioms.NullStress
