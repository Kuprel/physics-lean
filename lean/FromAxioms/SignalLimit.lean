import FromAxioms.SignalPairs
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Resolving sharp times in the analytic moments

Localize the real time in each argument independently. Multilinearity
extracts the product probability density. Continuity in real time at
positive depth then determines the unsmeared moment.
-/
namespace FromAxioms.SignalLimit
open Filter Topology MeasureTheory Complex Finset
open SignalEdge (E)
open SliceApprox (ρ smooth near bump)
open TimeGaps (positions)
open SharpAnalytic (M)
open SectionDecay (Times Tests q)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open BulkDistribution (Test)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {r y t : ℝ} {ht : Weak t}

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
  simp only [q,focus,dif_pos hr]
  change SliceSections.sectionAt (u i) (smooth (F i) (s i) hr) x =
    ρ (s i) hr (u i) * SliceSections.sectionAt (u i) (F i) x
  rw [SliceSections.apply,SliceSections.apply,SliceApprox.smooth_apply]
  dsimp only
  ring

variable (A : Model ht) (X : ScalarHamiltonian.K A)

def value (F : Tests k) (y : ℝ) (u : Times k) :=
  ⟪X,SharpAnalytic.vec A (positions u y) (q u F)⟫_ℂ

theorem weighted (s : Times k) (F : Tests k) (hr : 0 < r) (p : 0 < y) :
    value A X (focus s F r) y = fun u => weight s hr u • value A X F y u := by
  funext u
  let B := SliceMaps.operator A some (TimeGaps.below u p)
  rw [value,extract _ _ _ hr,value,
    SharpAnalytic.read A (TimeGaps.below u p),SharpAnalytic.read A (TimeGaps.below u p)]
  change ⟪X,B (fun i => ρ (s i) hr (u i) • q u F i)⟫_ℂ = weight s hr u • ⟪X,B (q u F)⟫_ℂ
  rw [B.map_smul_univ,weight,← Complex.coe_smul,inner_smul_right,← Complex.coe_smul,smul_eq_mul]

theorem projected (s : Times k) (F : Tests k) (p : 0 < y) :
    Tendsto (fun r => SignalEdge.projected A X (focus s F r) (-(y:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (value A X F y s)) := by
  have b : (-(y:ℂ)*I).im < 0 := by simpa using p
  have c : Continuous (value A X F y) := SignalEdge.cont A X F b
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,a,h⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := s)) (ε/2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT a] with r hr
  have e : Integrable (value A X (focus s F r) y) volume :=
    SignalEdge.integrable A X (focus s F r) b
  rw [weighted A X s F hr.1 p] at e
  rw [dist_eq_norm]
  change ‖(∫ u, value A X (focus s F r) y u) - value A X F y s‖ < ε
  rw [weighted A X s F hr.1 p]
  refine lt_of_le_of_lt (average hr.1 e fun u d => ?_) (half_lt_self hε)
  rw [← dist_eq_norm]
  exact (h (d.trans_lt hr.2)).le

theorem limit (s : Times k) (F : Tests k) (p : 0 < y) :
    Tendsto (fun r => E A (focus s F r) (-(y:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (M A (positions s y) (q s F))) :=
  projected A (ScalarHamiltonian.vacuum A) s F p

end
end FromAxioms.SignalLimit
