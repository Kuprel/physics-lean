import math.AbelMeasure

/-!
# The spatial line integral determines the radial profile

Subtract two line readings and integrate once more. The polar
identity recovers the primitive up to an additive constant. Its
derivative exists at every positive time.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

variable {F G : ℝ → ℝ} {a b : ℝ}

def FiniteLines (F : ℝ → ℝ) := ∀ t, 0 < t → Integrable (fun x => F (radius t x))

theorem FiniteLines.scan_eq (i : FiniteLines F) (p : 0 < a) (q : 0 < b) (y : ℝ) :
    scan F a b y = line F (radius a y) - line F (radius b y) := by
  rw [scan,section_eq,line,line,← integral_sub (i _ (positive p y)) (i _ (positive q y))]
  rfl

theorem primitives (c : Profile F) (d : Profile G) (i : FiniteLines F) (j : FiniteLines G)
    (e : ∀ t, 0 < t → line F t = line G t) (p : 0 < a) (h : a ≤ b) :
    primitive F b - primitive F a = primitive G b - primitive G a := by
  have q := p.trans_le h
  have k : scan F a b = scan G a b := by
    funext y
    rw [i.scan_eq p q,j.scan_eq p q,e _ (positive p y),e _ (positive q y)]
  have z := c.scan_eq p h
  rw [k,d.scan_eq p h] at z
  rw [c.primitive_diff p q,d.primitive_diff p q]
  exact mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) z.symm

theorem injective (c : Profile F) (d : Profile G) (i : FiniteLines F) (j : FiniteLines G)
    (e : ∀ t, 0 < t → line F t = line G t) (p : 0 < a) :
    F a = G a := by
  have s : primitive F =ᶠ[𝓝 a] primitive G := by
    filter_upwards [lt_mem_nhds p] with b q
    rcases le_total 1 b with k|k
    · have u := primitives c d i j e zero_lt_one k
      simpa [primitive] using u
    have u := primitives c d i j e q k
    simpa [primitive] using u
  have k := (c.primitive_deriv p).unique ((d.primitive_deriv p).congr_of_eventuallyEq s)
  exact mul_left_cancel₀ p.ne' k

end
end Theory.RadialTrace
