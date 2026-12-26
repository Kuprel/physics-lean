import Mathlib
import math.Irreducible

/-!
# Contractions of lists

Choose a slot in the second word to contract with the leading slot of
the first. The recursion counts all pairings, including repeated letters.
-/
namespace Theory.Ruelle
open Filter
open scoped InnerProductSpace Topology
noncomputable section

variable {I E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def pick (c : I → ℂ) (f : List I → E) : List I → E
  | [] => 0
  | i :: l => c i • f l + pick c (fun w => f (i :: w)) l

theorem linear_pick (T : E →ₗ[ℂ] F) (c : I → ℂ) (f : List I → E) (l : List I) :
    T (pick c f l) = pick c (fun w => T (f w)) l := by
  induction l generalizing f with
  | nil => exact map_zero T
  | cons i l ih => rw [pick, map_add, map_smul, ih, pick]

theorem map_pick (T : E →L[ℂ] F) (c : I → ℂ) (f : List I → E) (l : List I) :
    T (pick c f l) = pick c (fun w => T (f w)) l := linear_pick T.toLinearMap c f l

theorem tendsto_pick (c : I → ℂ) (f : ℝ → List I → E) (g : List I → E) (l : List I)
    (h : ∀ w : List I, w.Sublist l → Tendsto (fun t => f t w) atTop (𝓝 (g w))) :
    Tendsto (fun t => pick c (f t) l) atTop (𝓝 (pick c g l)) := by
  induction l generalizing f g with
  | nil => exact tendsto_const_nhds
  | cons i l ih =>
    exact ((h l (List.Sublist.cons _ (.refl _))).const_smul (c i)).add
      (ih (fun t w => f t (i :: w)) (fun w => g (i :: w))
        (fun w hw => h _ (.cons_cons _ hw)))

def wick (v : I → K) : List I → List I → ℂ
  | [] => fun r => if r = [] then 1 else 0
  | i :: l => pick (fun j => ⟪v i, v j⟫_ℂ) (wick v l)

/-- The pairing of two one-particle words is the original inner product. -/
theorem wick_singleton (v : I → K) (i j : I) :
    wick v [i] [j] = ⟪v i, v j⟫_ℂ := by
  simp [wick,pick]

/-- Each of the two bijections of slots contributes, even if letters coincide. -/
theorem wick_pair (v : I → K) (i j k l : I) :
    wick v [i,j] [k,l] = ⟪v i, v k⟫_ℂ * ⟪v j, v l⟫_ℂ +
      ⟪v i, v l⟫_ℂ * ⟪v j, v k⟫_ℂ := by
  simp [wick,pick]

end
end Theory.Ruelle
