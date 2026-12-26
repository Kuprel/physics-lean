import math.SharpRotation

/-!
# Rotation identity at strictly ordered times

At positive ordered Euclidean times the infinitesimal identity survives
localization of every time slot. Only one-dimensional integration by
parts is needed. The other slots use positivity of normalized averages.
-/
namespace Theory.SharpWard
open Filter Topology Function Complex Finset

open BulkDistribution (Test)

open PlaneWard (X generator)
open PlaneAction (rotation)

open SliceMaps (Spatial restrict)

open SharpAnalytic (tube)
open FiniteTube (axis)
open SectionDecay (Tests Times Profiles q)
open SliceApprox (smooth)
noncomputable section
variable {k : ℕ} {t r : ℝ} {s : Times k}

theorem positive (h : axis s ∈ tube k) (i : Fin k) : 0 < s i := by
  suffices ∀ n, ∀ j : Fin k, j.val = n → 0 < s j from this _ _ rfl
  intro n
  induction n with
  | zero =>
    intro j p
    have a : (TimeGaps.gaps 0 (axis s) j).im < 0 := h j
    simpa [TimeGaps.gaps,TimeGaps.previous,axis,p] using a
  | succ n ih =>
    intro j p
    let u : Fin k := ⟨j.val-1,by omega⟩
    have a : (TimeGaps.gaps 0 (axis s) j).im < 0 := h j
    have b : 0 < j.val := by omega
    have c : 0 < s u := ih u (by unfold u; simp [p])
    have e : s u < s j := by
      rw [TimeGaps.gaps,TimeGaps.previous,dite_eq_left b] at a
      change (axis s j - axis s u).im < 0 at a
      simp only [axis,sub_im,mul_im,neg_re,ofReal_re,I_im,mul_one,neg_im,
        ofReal_im,neg_zero,I_re,mul_zero,add_zero] at a
      linarith
    exact c.trans e

def probes (s : Times k) (F : Tests k) (r : ℝ) : Tests k :=
  if hr : 0 < r then fun j => smooth (F j) (s j) hr else F

end
end Theory.SharpWard
