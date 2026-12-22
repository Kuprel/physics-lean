import math.SignalTube
import math.SchwingerBoxes
import math.TimeFlux
import math.SliceIntegral

/-!
# Integrating the connected Euclidean kernel

Integration in the first time variable inserts the ordinary field in
that slot. Cyclic permutation puts the next variable in front. The
identity allows a displacement of each integration coordinate.
-/
namespace Theory.SignalIntegration
open MeasureTheory Complex

open BulkDistribution (Test)

open SectionDecay (Tests Times)
open SliceIntegral (CompactTime)
noncomputable section
variable {t : ℝ}

theorem front {k : ℕ} (f : Times (k+1) → ℂ) (h : Integrable f volume) :
    Integrable (fun u : Times k => ∫ x : ℝ, f (Fin.cons x u)) volume ∧
    (∫ t, f t) = ∫ u : Times k, ∫ x : ℝ, f (Fin.cons x u) := by
  have a := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have b := a.integrable_comp_of_integrable h
  rw [Measure.volume_eq_prod] at b
  have c : Integrable (fun u : Times k => ∫ x : ℝ, f ((0 : Fin (k+1)).insertNth x u)) volume :=
    b.integral_prod_right
  simpa only [Fin.insertNth_zero'] using And.intro c (TimeFlux.fubini 0 h)

theorem iterated (f : Times 4 → ℂ) (h : Integrable f volume) :
    (∫ t, f t) = ∫ d : ℝ, ∫ c : ℝ, ∫ b : ℝ, ∫ a : ℝ, f ![a,b,c,d] := by
  obtain ⟨p,e⟩ := front f h
  obtain ⟨q,u⟩ := front _ p
  obtain ⟨r,v⟩ := front _ q
  obtain ⟨_,w⟩ := front _ r
  rw [e,u,v,w,Measure.volume_pi_eq_dirac (0 : Times 0),integral_dirac]
  have j : (0 : Times 0) = ![] := Subsingleton.elim _ _
  rw [j]
  rfl

end
end Theory.SignalIntegration
