import math.AbelRadius
import math.LaplaceWindowLimit

/-!
# Finite spatial grids for a radial kernel

An equally spaced row in a new coordinate sends a radial profile
to a finite sum of profiles in the remaining coordinates. All bounds
here hold for each row length and spacing.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open LaplaceTests Finset

def lift (F : ℝ → ℝ) (n : ℕ) (d t : ℝ) := row (fun k => F (radius t (k*d))) n

def pairs (F : ℝ → ℝ) := ∀ n d k e, Positive (lift (lift F n d) k e)
def triples (F : ℝ → ℝ) := ∀ n d, pairs (lift F n d)

variable {F : ℝ → ℝ}

theorem lift_one (F : ℝ → ℝ) (d : ℝ) {t : ℝ} (p : 0 < t) :
    lift F 1 d t = F t := by simp [lift,row,zero p.le]

theorem lift_congr {G : ℝ → ℝ} (h : ∀ t : ℝ, 0 < t → F t = G t)
    (n : ℕ) (d : ℝ) {t : ℝ} (p : 0 < t) : lift F n d t = lift G n d t := by
  unfold lift row
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _ (positive p _)

theorem Profile.lifted (c : Profile F) (n : ℕ) (d : ℝ) : Profile (lift F n d) where
  continuous := by
    unfold lift row
    refine continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ => ?_
    exact c.continuous.comp (by unfold radius; fun_prop) fun _ p => positive p _
  nonneg := by
    intro t p
    unfold lift row
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => c.nonneg _ (positive p _)
  anti := by
    intro t a u b h
    unfold lift row
    apply sum_le_sum
    intro _ _
    apply sum_le_sum
    intro _ _
    exact c.anti (positive a _) (positive b _) (increasing (le_of_lt a) h _)
  decay := by
    have h : Tendsto (lift F n d) atTop
        (𝓝 (∑ _i ∈ range n, ∑ _j ∈ range n, (0:ℝ))) :=
      tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => c.decay.comp (late _)
    simpa using h

theorem pairs.line (h : pairs F) : Positive F :=
  Positive.congr (h 1 0 1 0) fun _ p => by rw [lift_one _ _ p,lift_one _ _ p]

theorem triples.line (h : triples F) : Positive F :=
  Positive.congr (pairs.line (h 1 0)) fun _ p => lift_one _ _ p

theorem triples.profile (p : triples F) (h : Tendsto F atTop (𝓝 0)) : Profile F :=
  ⟨Positive.continuous (triples.line p),Positive.nonneg (triples.line p),
    Positive.antitone (triples.line p),h⟩

end
end Theory.RadialTrace
