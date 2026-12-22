import math.SignalLimit
import physics.SignalPairs

/-!
# Resolving sharp times in the analytic moments

Localize the real time in each argument independently. Multilinearity
extracts the product probability density. Continuity in real time at
positive depth then determines the unsmeared moment.
-/
namespace Theory.SignalLimit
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
end Theory.SignalLimit
