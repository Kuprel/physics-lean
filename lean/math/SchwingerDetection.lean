import math.SchwingerMoving

/-!
# Detecting the joint boundary by compact spacetime tests

A compact time test detects the boundary at a specified spatial position.
Continuity in the four spatial displacements then gives a compact spatial
test inside any prescribed neighborhood of that position.
-/
namespace Theory.SchwingerDetection
open Filter Topology MeasureTheory Set
open SchwingerParameters
open SchwingerProfiles (Gaps)
open SchwingerMoving (Space Test Joint move)
open SchwartzSlice (slice)

open scoped ContDiff
noncomputable section
variable {t : ℝ} (a : Setup)

theorem tensor {g : Space → ℝ} (d : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (p : FiniteEdge.Test (Fin 3)) (c : HasCompactSupport ⇑p) :
    ∃ q : Test, HasCompactSupport ⇑q ∧ tsupport ⇑q ⊆ tsupport g ×ˢ tsupport ⇑p ∧
      ∀ x, slice x q = g x • p := by
  let h : Space × Gaps → ℂ := fun z => g z.1 • p z.2
  have r : tsupport h ⊆ tsupport g ×ˢ tsupport ⇑p := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    change h z ≠ 0 at hz
    exact ⟨subset_tsupport _ (fun e => hz (by simp [h,e])),
      subset_tsupport _ (fun e => hz (by simp [h,e]))⟩
  have j : HasCompactSupport h :=
    (k.isCompact.prod c.isCompact).of_isClosed_subset (isClosed_tsupport _) r
  have v : ContDiff ℝ ∞ h := (d.comp contDiff_fst).smul ((p.smooth ⊤).comp contDiff_snd)
  refine ⟨j.toSchwartzMap v,j,r,fun x => ?_⟩
  ext u
  rw [SchwartzSlice.apply]
  rfl

def Detected (L : Joint) (x : Space) :=
  ∀ V : Set Space, IsOpen V → x ∈ V → ∀ U : Set Gaps, IsOpen U → U.Nonempty →
    ∃ q : Test, HasCompactSupport ⇑q ∧ tsupport ⇑q ⊆ V ×ˢ U ∧ L q ≠ 0

theorem origin (f : Probes a.width) : move a f 0 = f := by
  funext i
  apply Subtype.ext
  ext x
  exact congrArg (f i).val (sub_zero x)

def Region (L : Joint) :=
  ∃ V : Set Space, IsOpen V ∧ 0 ∈ V ∧ ∀ x ∈ V, Detected L x

end
end Theory.SchwingerDetection
