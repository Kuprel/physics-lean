import math.AbelLift
import math.AbelSlices

/-!
# Positive two-dimensional averages of time differences

For each fixed grid in the first spatial coordinate average along
the other coordinate. Finiteness and continuity of the resulting
slices allow a second spatial limit.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open LaplaceTests Finset

def strip (F : ℝ → ℝ) (h : ℝ) (n : ℕ) (d t x : ℝ) :=
  row (fun i => sectionAt F t (t+h) (i*d) x) n

theorem strip_eq (F : ℝ → ℝ) (h : ℝ) (n : ℕ) (d t x : ℝ) :
    strip F h n d t x = lift F n d (radius t x) - lift F n d (radius (t+h) x) := by
  have e (a : ℝ) (y : ℝ) : radius a (radius y x) = radius (radius a x) y := by
    rw [← collapse,exchange]
  simp only [strip,lift,row,sectionAt,diff,e,Finset.sum_sub_distrib]

variable {F : ℝ → ℝ} {t h : ℝ}

theorem pairs.strip_lines (b : pairs F) (u : 0 ≤ h) (n : ℕ) (d : ℝ) :
    Lines (strip F h n d) := by
  intro k e
  apply Positive.congr (Positive.drop (b n d k e) u)
  intro r _
  simp only [strip_eq,lift,row,Finset.sum_sub_distrib]

theorem strip_even (F : ℝ → ℝ) (h : ℝ) (n : ℕ) (d t x : ℝ) :
    strip F h n d t |x| = strip F h n d t x := by
  rw [strip_eq,strip_eq,even,even]

variable (c : Profile F)
include c

theorem strip_cont (u : 0 ≤ h) (n : ℕ) (d : ℝ) (p : 0 < t) :
    Continuous (strip F h n d t) := by
  unfold strip row
  refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_
  exact c.section_cont p (le_add_of_nonneg_right u) _

theorem strip_finite (u : 0 ≤ h) (n : ℕ) (d : ℝ) (p : 0 < t) :
    Integrable (strip F h n d t) := by
  unfold strip row
  refine integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => ?_
  exact c.section_finite p (le_add_of_nonneg_right u) _

theorem strip_integral (u : 0 ≤ h) (n : ℕ) (d : ℝ) (p : 0 < t) :
    (∫ x, strip F h n d t x) = row (fun i => scan F t (t+h) (i*d)) n := by
  have k (i j : ℕ) := c.section_finite p (le_add_of_nonneg_right u) ((Nat.dist i j:ℝ)*d)
  unfold strip row
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => k i j))]
  refine sum_congr rfl fun i _ => ?_
  exact integral_finsetSum _ (fun j _ => k i j)

theorem pairs.scan_lines (b : pairs F) (u : 0 ≤ h) :
    Lines (fun t => scan F t (t+h)) := by
  intro n d
  apply Positive.congr (Lines.integrate (b.strip_lines u n d)
    (fun _ p => strip_cont c u n d p) (fun _ p => strip_finite c u n d p)
    (fun t _ => strip_even F h n d t))
  exact fun _ p => strip_integral c u n d p

theorem pairs.average (b : pairs F) (u : 0 ≤ h) :
    Positive (fun t => ∫ x in t..t+h, x * F x) := by
  have w := Lines.integrate (pairs.scan_lines c b u)
    (fun _ p => c.scan_cont p (le_add_of_nonneg_right u))
    (fun _ p => c.scan_finite p (le_add_of_nonneg_right u))
    (fun _ _ => scan_even _ _ _)
  apply Positive.congr (Positive.scale (c := (2 * Real.pi)⁻¹) w (by positivity))
  intro t p
  rw [c.scan_eq p (le_add_of_nonneg_right u),inv_mul_cancel_left₀ (by positivity : 2*Real.pi ≠ 0)]

end
end Theory.RadialTrace
