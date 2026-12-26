import math.SignalPairs
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Resolving sharp times in the analytic moments

Localize the real time in each argument independently. Multilinearity
extracts the product probability density. Continuity in real time at
positive depth then determines the unsmeared moment.
-/
namespace Theory.SignalLimit
open Filter Topology MeasureTheory Complex Finset

open SliceApprox (ρ smooth near bump)
open TimeGaps (positions)

open SectionDecay (Times Tests q)

open BulkDistribution (Test)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {r y t : ℝ}

def weight (s : Times k) (hr : 0 < r) (u : Times k) := ∏ i, ρ (s i) hr (u i)
def focus (s : Times k) (F : Tests k) (r : ℝ) : Tests k :=
  fun i => if hr : 0 < r then smooth (F i) (s i) hr else F i

theorem unit (s : Times k) (hr : 0 < r) : (∫ u, weight s hr u) = 1 := by
  have e (i : Fin k) : (∫ x, ρ (s i) hr x) = 1 := (bump (s i) hr).integral_normed
  rw [show weight s hr = fun u => ∏ i, ρ (s i) hr (u i) from rfl,
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => ℝ) (fun i => ρ (s i) hr)]
  simp only [e,prod_const_one]

theorem integrable (s : Times k) (hr : 0 < r) : Integrable (weight s hr) volume :=
  Integrable.fintype_prod (μ := fun _ : Fin k => volume) (f := fun i => ρ (s i) hr)
    fun i => (bump (s i) hr).integrable_normed

theorem nonneg (s : Times k) (hr : 0 < r) (u : Times k) : 0 ≤ weight s hr u :=
  prod_nonneg fun i _ => (bump (s i) hr).nonneg_normed (u i)

theorem nearby {s u : Times k} {hr : 0 < r} (h : weight s hr u ≠ 0) : dist u s ≤ r := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
  have a : ρ (s i) hr (u i) ≠ 0 := fun p => h (prod_eq_zero (mem_univ i) p)
  have b := near _ _ a
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr b.1)]
  linarith

theorem average {K : Times k → ℂ} {s : Times k} (hr : 0 < r) {ε : ℝ}
    (a : Integrable (fun u => weight s hr u • K u))
    (h : ∀ u, dist u s ≤ r → ‖K u - K s‖ ≤ ε) :
    ‖(∫ u, weight s hr u • K u) - K s‖ ≤ ε := by
  have b := integrable s hr
  have e : (∫ u, weight s hr u • K u) - K s =
      ∫ u, (weight s hr u • K u - weight s hr u • K s) := by
    rw [integral_sub a (b.smul_const _),integral_smul_const,unit,one_smul]
  have m : (∫ u, weight s hr u * ε) = ε := by rw [integral_mul_const,unit,one_mul]
  rw [e]
  refine le_trans (norm_integral_le_of_norm_le (b.mul_const ε) ?_) m.le
  apply ae_of_all
  intro u
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (nonneg _ _ _)]
  by_cases p : weight s hr u = 0
  · simp [p]
  exact mul_le_mul_of_nonneg_left (h u (nearby p)) (nonneg _ _ _)

theorem extract (s u : Times k) (F : Tests k) (hr : 0 < r) :
    q u (focus s F r) = fun i => ρ (s i) hr (u i) • q u F i := by
  funext i
  apply Subtype.ext
  ext x
  simp only [q,focus,dite_eq_left hr]
  change SliceSections.sectionAt (u i) (smooth (F i) (s i) hr) x =
    ρ (s i) hr (u i) * SliceSections.sectionAt (u i) (F i) x
  rw [SliceSections.apply,SliceSections.apply,SliceApprox.smooth_apply]
  dsimp only
  ring

end
end Theory.SignalLimit
