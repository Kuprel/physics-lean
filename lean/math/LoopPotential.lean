import math.LoopConvexity
import math.LoopSlopes
import Mathlib.Analysis.Convex.Deriv

/-!
# Long-time slopes of the logarithm

Separate convexity makes the limiting potential concave. At any
point where the potential has a derivative, it determines even the
shrinking spatial secants of the finite-time quotient.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set
variable {G : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {F : ℕ → ℝ}

def Potential (G : ℝ → ℝ → ℝ) (V : ℝ → ℝ) :=
  ∀ x : ℝ, 0 < x → Tendsto (fun t => G x t/t) atTop (𝓝 (-V x))

def Tangents (V : ℝ → ℝ) (F : ℕ → ℝ) :=
  ∀ R : ℕ, 0 < R → HasDerivAt V (F R) R

theorem ConvexRows.per_time (d : ConvexRows G) {t : ℝ} (a : 0 < t) :
    ConvexOn ℝ (Ioi 0) (fun x => G x t/t) := by
  simpa only [smul_eq_mul,div_eq_inv_mul] using (d.space t a).smul (inv_nonneg.mpr a.le)

theorem Potential.convex (p : Potential G V) (d : ConvexRows G) :
    ConvexOn ℝ (Ioi 0) (fun x => -V x) :=
  Pointwise.convex (f:=fun t x => G x t/t) (l:=atTop) p
    ((eventually_gt_atTop 0).mono fun _ h => d.per_time h)

theorem Potential.supports (p : Potential G V) (d : ConvexRows G) (a : Tangents V F) :
    ForceTauberian.supports (fun r => V r) F := by
  refine ⟨1,?_⟩
  intro r s u v
  have h : 0 < (r:ℝ) := by exact_mod_cast u
  have k : 0 < (s:ℝ) := by exact_mod_cast v
  have g : HasDerivAt (fun x => -V x) (-F r) r := (a r u).neg
  have f := p.convex d
  rcases lt_trichotomy (r:ℝ) s with e|e|e
  · have b := f.le_slope_of_hasDerivAt h k e g
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr e)] at b
    linarith
  · simp [e]
  have b := f.slope_le_of_hasDerivAt k h e g
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr e)] at b
  linarith

theorem Potential.moving (p : Potential G V) (d : ConvexRows G)
    {X : Type*} {l : Filter X} {u t : X → ℝ} {x f : ℝ}
    (b : 0 < x) (a : HasDerivAt V f x) (h : Tendsto t l atTop)
    (s : Tendsto u l (𝓝 x)) (j : ∀ᶠ i in l, u i ≠ x) :
    Tendsto (fun i => slope (fun y => G y (t i)/t i) x (u i)) l (𝓝 (-f)) := by
  have q : Pointwise l (fun i y => G y (t i)/t i) (fun y => -V y) :=
    fun y k => (p y k).comp h
  exact q.moving ((h.eventually (eventually_gt_atTop 0)).mono fun _ e => d.per_time e)
    b a.neg s j

end
end Theory.LoopBounds
