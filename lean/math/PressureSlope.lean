import Mathlib
import math.Irreducible

/-!
# Responses from limits of pressures

A pressure may be a log partition function, the log of a Euclidean
correlation, or a function of a real external source. A supporting line
bounds the response between two secants. Thus pointwise convergence, even
without convergence of derivatives as an input, suffices at smooth points.
-/

namespace Theory.PressureSlope
noncomputable section
open Filter Topology Set

/-- A lower supporting line of slope `a` at `x` on the specified set. -/
def Supports (I : Set ℝ) (p : ℝ → ℝ) (x a : ℝ) : Prop :=
  ∀ y ∈ I, a * (y - x) ≤ p y - p x

variable {I : Set ℝ} {p : ℝ → ℝ} {x y a b : ℝ}

theorem Supports.left (h : Supports I p x a) (hy : y ∈ I) (e : y < x) :
    slope p x y ≤ a := by
  rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr e)]
  exact h y hy

theorem Supports.right (h : Supports I p x a) (hy : y ∈ I) (e : x < y) :
    a ≤ slope p x y := by
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr e)]
  exact h y hy

theorem Supports.ordered (h : Supports I p x a) (k : Supports I p y b)
    (hx : x ∈ I) (hy : y ∈ I) (e : x < y) : a ≤ b := by
  have u := h.right hy e
  rw [slope_comm] at u
  exact u.trans (k.left hx e)

theorem Supports.scale (h : Supports I p x a) {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    Supports I (fun z => r * (p z - c)) x (r*a) := by
  intro y hy
  linarith [mul_le_mul_of_nonneg_left (h y hy) hr]

section
variable {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ} {s : ι → ℝ}

/-- The support inequality passes to pointwise limits, including across
a phase transition, when the selected responses have a limit. -/
theorem limit [l.NeBot] (hx : x ∈ I) (hf : ∀ y ∈ I, Tendsto (fun i => f i y) l (𝓝 (p y)))
    (hs : Tendsto s l (𝓝 a)) (h : ∀ᶠ i in l, Supports I (f i) x (s i)) :
    Supports I p x a := by
  intro y hy
  exact le_of_tendsto_of_tendsto (hs.mul_const (y-x)) ((hf y hy).sub (hf x hx))
    (h.mono fun _ h' => h' y hy)

/-- At a smooth limiting pressure the responses converge automatically.
No smoothness at finite size and no uniformity in the parameters are needed. -/
theorem response (hx : I ∈ 𝓝 x) (hf : ∀ y ∈ I, Tendsto (fun i => f i y) l (𝓝 (p y)))
    (h : ∀ᶠ i in l, Supports I (f i) x (s i)) (d : HasDerivAt p a x) :
    Tendsto s l (𝓝 a) := by
  have sec (y : ℝ) (hy : y ∈ I) :
      Tendsto (fun i => slope (f i) x y) l (𝓝 (slope p x y)) := by
    simp only [slope_def_field]
    exact ((hf y hy).sub (hf x (mem_of_mem_nhds hx))).div_const _
  apply tendsto_order.2
  constructor
  · intro u hu
    have m := (d.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).eventually (lt_mem_nhds hu)
    have e : ∀ᶠ y in 𝓝[<] x, y ∈ I ∧ y < x :=
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hx)).and self_mem_nhdsWithin
    obtain ⟨y,⟨hy,lt⟩,lo⟩ := (e.and m).exists
    filter_upwards [h,(sec y hy).eventually (lt_mem_nhds lo)] with i hi low
    exact lt_of_lt_of_le low (hi.left hy lt)
  · intro u hu
    have m := (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually (gt_mem_nhds hu)
    have e : ∀ᶠ y in 𝓝[>] x, y ∈ I ∧ x < y :=
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hx)).and self_mem_nhdsWithin
    obtain ⟨y,⟨hy,lt⟩,up⟩ := (e.and m).exists
    filter_upwards [h,(sec y hy).eventually (gt_mem_nhds up)] with i hi high
    exact lt_of_le_of_lt (hi.right hy lt) high

end
end
end Theory.PressureSlope
