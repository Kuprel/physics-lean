import math.BMNDiagramReduction

/-!
# Existence and uniqueness for the reduced propagator identities
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology

def reduced (t : Edges) (r e Z : ℝ) :=
  let S := 1-(3+r)*e
  (S*firstEdge t e+4*e*secondEdge t e (1+r*e)+4*e*(1+e)*Z)/(2*(1+e)*S)

theorem rules_iff (t : Edges) (r e G Z : ℝ) (p : 0 < e) (h : 0 < 1-(3+r)*e) :
    (∃ x, Rules t (4-2*e) e (1+r*e) G Z x) ↔ G = reduced t r e Z := by
  let S := 1-(3+r)*e
  have u : 2*(1+e)*S ≠ 0 := by dsimp only [S]; positivity
  rw [reduced,eq_div_iff u]
  constructor
  · rintro ⟨x,q⟩
    obtain ⟨a,b⟩ := eliminate q
    dsimp only [S]
    linear_combination (1-(3+r)*e)*a + 4*e*b
  · intro q
    let V := (2*S*G-(4+r)*e*Z-secondEdge t e (1+r*e))/S
    have v : S*V=2*S*G-(4+r)*e*Z-secondEdge t e (1+r*e) :=
      mul_div_cancel₀ _ h.ne'
    refine ⟨_,restore (V := V) ?_ ?_⟩
    · apply mul_left_cancel₀ (show S ≠ 0 from h.ne')
      dsimp only [S] at v ⊢
      linear_combination q + 4*e*v
    · dsimp only [S] at v
      linear_combination -v

/-- The finite master function is in units with the common loop
measure removed. After dividing by two unit bubbles it enters as e² M. -/
def graph (r : ℝ) (M : ℝ → ℝ) (e : ℝ) := reduced (edges r e) r e (e^2*M e)

theorem graph_unique (r : ℝ) (M : ℝ → ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ G, (∃ x, Rules (edges r e) (4-2*e) e (1+r*e) G (e^2*M e) x)
      ↔ G = graph r M e := by
  filter_upwards [self_mem_nhdsWithin,positive_factor (-(3+r))] with e he h G
  exact rules_iff _ _ _ _ _ he (by linarith)

end
end Theory.PlaneWave.Diagram
