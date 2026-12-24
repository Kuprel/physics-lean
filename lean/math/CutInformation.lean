import math.ContinuumCuts
import math.GeometricCuts
import math.ZhangYeung
import math.RegisterPurification

/-!
# Four-region entropy inequalities from holographic cuts

Label four disjoint boundary regions. Unlabelled points may remain. Only one area functional and one
common regulator are used. In the continuum versions every union of labelled regions, also the empty one, must be allowed.
-/

namespace Theory.HomologyCuts
open RegisterEntropy ZhangYeung UnsolvedTargets
open MeasureTheory
noncomputable section
variable {V B : Type*} {ι : Type} [DecidableEq ι]

/-- The boundary region consisting of the labels in `s`. -/
def region (label : B → Option ι) (s : Finset ι) (b : B) : Bool :=
  decide (label b ∈ lift s)

theorem region_union (label : B → Option ι) (s t : Finset ι) :
    region label (s ∪ t) = fun b => region label s b || region label t b := by
  funext b
  unfold region
  cases label b <;> simp

theorem region_inter (label : B → Option ι) (s t : Finset ι) :
    region label (s ∩ t) = fun b => region label s b && region label t b := by
  funext b
  unfold region
  cases label b <;> simp

theorem region_disjoint (label : B → Option ι) {s t : Finset ι} (sep : Disjoint s t)
    (b : B) : (region label s b && region label t b) = false := by
  rw [← congrFun (region_inter label s t) b, Finset.disjoint_iff_inter_eq_empty.mp sep]
  unfold region
  cases label b <;> simp

def cutProfile (H : (B → Bool) → ℝ) (label : B → Option ι) (s : Finset ι) :=
  H (region label s)

theorem cut_submodular (H : (B → Bool) → ℝ) (label : B → Option ι)
    (h : ∀ s t, H (fun b => region label s b && region label t b) +
      H (fun b => region label s b || region label t b) ≤ H (region label s) + H (region label t)) :
    Submodular (cutProfile H label) := by
  intro a b
  unfold cutProfile
  rw [region_union, region_inter, add_comm]
  exact h _ _

theorem four_regions (H : (B → Bool) → ℝ) (label : B → Option (Fin 4))
    (pos : ∀ s, 0 ≤ H (region label s))
    (h : ∀ s t, H (fun b => region label s b && region label t b) +
      H (fun b => region label s b || region label t b) ≤ H (region label s) + H (region label t))
    (m : H (region label {0}) + H (region label {1}) + H (region label {2}) +
        H (fun b => region label {0} b || region label {1} b || region label {2} b) ≤
      H (fun b => region label {0} b || region label {1} b) +
        H (fun b => region label {0} b || region label {2} b) +
        H (fun b => region label {1} b || region label {2} b)) :
    zhangYeung (cutProfile H label) := by
  apply of_monogamy (cut_submodular H label h) (pos _)
  simp only [← region_union, Finset.singleton_union] at m
  rw [show (fun b => region label {0} b || region label {1} b || region label {2} b) =
      region label {0,1,2} by
    funext b
    unfold region
    cases label b <;> simp [Bool.or_assoc]] at m
  unfold info condInfo cutProfile
  linarith

private theorem nonnegative {a : (V → Bool) → ℝ} {x : V → Bool}
    (h : ∃ w : Bits → Bits → ℝ, (∀ i j, 0 ≤ w i j) ∧
      ∀ f, a (f ∘ code x x x) = cost w f) : 0 ≤ a x := by
  obtain ⟨w,hw,h⟩ := h
  rw [show a x = _ from h first]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (by positivity)

theorem Model.zhang_yeung (M : Model V B) (label : B → Option (Fin 4)) :
    zhangYeung (cutProfile M.entropy label) := by
  refine four_regions _ _ ?_ (fun _ _ => strong_subadditivity M _ _) (monogamy M _ _ _
    (region_disjoint _ (by decide)) (region_disjoint _ (by decide)) (region_disjoint _ (by decide)))
  intro s
  obtain ⟨x,_,eq⟩ := M.minimum (region label s)
  rw [← eq]
  exact nonnegative (M.interfaces x x x)

variable [MeasurableSpace V]

theorem Regulated.zhang_yeung (M : Regulated V B) (label : B → Option (Fin 4))
    (ok : ∀ s, M.allowed (region label s)) : zhangYeung (cutProfile M.entropy label) := by
  refine four_regions _ _ ?_ (fun s t => M.strong_subadditivity (ok s) (ok t)) (M.monogamy
    (region_disjoint _ (by decide)) (region_disjoint _ (by decide)) (region_disjoint _ (by decide))
    (region_union label _ _ ▸ ok _) (region_union label _ _ ▸ ok _) (region_union label _ _ ▸ ok _))
  intro s
  obtain ⟨x,_,eq,hx⟩ := M.minimum _ (ok s)
  rw [← eq]
  exact nonnegative (M.interfaces hx hx hx)

theorem SurfaceCuts.zhang_yeung (M : SurfaceCuts V B) (label : B → Option (Fin 4))
    (ok : ∀ s, M.allowed (region label s)) : zhangYeung (cutProfile M.entropy label) := by
  refine four_regions _ _ ?_ (fun s t => M.strong_subadditivity (ok s) (ok t)) (M.monogamy
    (region_disjoint _ (by decide)) (region_disjoint _ (by decide)) (region_disjoint _ (by decide))
    (region_union label _ _ ▸ ok _) (region_union label _ _ ▸ ok _) (region_union label _ _ ▸ ok _))
  intro s
  obtain ⟨x,_,hx,_⟩ := M.minimum _ (ok s)
  rw [← hx]
  exact ENNReal.toReal_nonneg

end
end Theory.HomologyCuts
