import FromAxioms.LocalOccupation
import FromAxioms.SheetReadout

/-!
# A local noisy detector receives information

The bit is chosen uniformly. Occupied means guess the particle,
empty means guess the hole. Keep every run of the experiment.
-/
namespace FromAxioms.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Fano

def ε (D : Setup) := error (uniform Bool) (read D) id
def received (D : Setup) := information (uniform Bool) (read D)

theorem error_rate (D : Setup) :
    ε D = 1/2 - (click D true - click D false)/4 := by
  simp [ε,error,uniform,read,noisy,Finset.sum_erase_eq_sub]
  ring

theorem better_than_chance (D : Setup) : 0 < ε D ∧ ε D < 1/2 := by
  have ht := (states D true).probability D.nonzero.2.2
  have hf := (states D false).probability D.nonzero.2.2
  change click D true ∈ Icc (0:ℝ) 1 at ht
  change click D false ∈ Icc (0:ℝ) 1 at hf
  rw [error_rate]
  constructor <;> linarith [ht.2,hf.1,contrast D]

theorem information_strict (D : Setup) :
    0 < log 2 - binEntropy (ε D) - ε D * log (2-1) ∧
    log 2 - binEntropy (ε D) - ε D * log (2-1) ≤ received D := by
  constructor
  · have hn : ε D ≠ 2⁻¹ := by simpa only [one_div] using (better_than_chance D).2.ne
    rw [show (2:ℝ)-1 = 1 by norm_num,log_one,mul_zero,sub_zero]
    exact sub_pos.mpr (binEntropy_lt_log_two.mpr hn)
  · have h := fano (by simp : 2 ≤ Fintype.card Bool) (law D).1 (law D).2 id
    simpa [received,ε] using h


end
end FromAxioms.NullFermion
