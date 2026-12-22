import math.SignalWindow
import physics.SchwingerMultitime
import physics.SignalIntegration

/-!
# Compatibility of the local fourth cumulant and the slab continuation

The time integral of the analytic connected function of the local
field over the original four windows is holomorphic along complex
lines. At imaginary displacements it is the connected Euclidean
correlation of the displaced probes.
-/
namespace Theory.SignalCompatibility
open MeasureTheory Complex Filter Topology
open SmearFourth (Weak)
open SectionDecay (Tests Times q)
open SchwingerWindows (Window)
open SchwingerMoving (Space)
open SchwingerProfiles (Gaps)
open SchwingerMultitime (displaced)
open SignalWindow (box compact spatial shift moved clock inside)
open TimeGaps (Points)
open SharpAnalytic (M)
open SignalPairs (Index pair)
open SignalTube (cumulant)
open HeatWords (domain)
open FiniteTube (axis)
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : ScalarTransfer.Model ht) (b : Window) (x : Space)

def sample (z : Points 3) (u : Times 4) :=
  cumulant A (q u (spatial b x)) (clock b u z)

def restricted (z : Points 3) := (box b).indicator (sample A b x z)

def W (z : Points 3) := ∫ u, restricted A b x z u

theorem joint {z : Points 3} (a : z ∈ domain (Fin 3)) {u : Times 4} (p : u ∈ box b) :
    ContinuousAt (Function.uncurry (sample A b x)) (z,u) := by
  have h := inside b a p
  have i := (SignalWindow.continuous b).continuousAt (x := (z,u))
  have j : ContinuousAt (fun v : Points 3 × Times 4 => q v.2 (spatial b x)) (z,u) :=
    (SectionDecay.joint.comp (f := fun v : Points 3 × Times 4 => (v.2,spatial b x))
      (continuous_snd.prodMk continuous_const)).continuousAt
  have c (l r : Index) (e : l < r) : ContinuousAt (fun v : Points 3 × Times 4 =>
      M A (pair (clock b v.2 v.1) l r) (pair (q v.2 (spatial b x)) l r)) (z,u) := by
    have k : ContinuousAt (fun v : Points 3 × Times 4 =>
        pair (q v.2 (spatial b x)) l r) (z,u) := by
      apply continuousAt_pi.mpr
      intro m
      fin_cases m
      · exact (continuous_apply l).continuousAt.comp j
      exact (continuous_apply r).continuousAt.comp j
    have v := (SignalTube.projection l r).continuous.continuousAt.comp i
    have d := (SharpAnalytic.joint A (SignalTube.selected h e)
      (pair (q u (spatial b x)) l r)).comp (x := (z,u))
      (f := fun v : Points 3 × Times 4 =>
        (pair (clock b v.2 v.1) l r,pair (q v.2 (spatial b x)) l r)) (v.prodMk k)
    exact d
  have w := (SharpAnalytic.joint A h (q u (spatial b x))).comp (x := (z,u))
    (f := fun v : Points 3 × Times 4 => (clock b v.2 v.1,q v.2 (spatial b x))) (i.prodMk j)
  exact ((w.sub
    ((c 0 1 (by decide)).mul (c 2 3 (by decide)))).sub
    ((c 0 2 (by decide)).mul (c 1 3 (by decide)))).sub
    ((c 0 3 (by decide)).mul (c 1 2 (by decide)))

theorem integrable {z : Points 3} (a : z ∈ domain (Fin 3)) :
    Integrable (restricted A b x z) volume := by
  rw [restricted,integrable_indicator_iff (compact b).measurableSet]
  refine ContinuousOn.integrableOn_compact (compact b) fun u h => ?_
  have v : ContinuousAt (fun r => (z,r)) u := continuousAt_const.prodMk continuousAt_id
  exact ((joint A b x a h).comp (x := u) (f := fun r => (z,r)) v).continuousWithinAt

theorem analytic (Z : ℂ → Points 3) (d : Differentiable ℂ Z)
    {w : ℂ} (h : Z w ∈ domain (Fin 3)) : DifferentiableAt ℂ (W A b x ∘ Z) w := by
  obtain ⟨r,p,e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((d.continuous.tendsto w) (FiniteTube.open_domain.mem_nhds h))
  let T := Metric.closedBall w r
  have l : ContinuousOn (fun v : ℂ × Times 4 => sample A b x (Z v.1) v.2) (T ×ˢ box b) :=
    fun v hv => ((joint A b x (e hv.1) hv.2).comp (x := v)
      (f := fun v : ℂ × Times 4 => (Z v.1,v.2))
      ((d.continuous.comp continuous_fst).continuousAt.prodMk continuousAt_snd)).continuousWithinAt
  obtain ⟨B,m⟩ := ((isCompact_closedBall w r).prod (compact b)).exists_bound_of_continuousOn l
  have f : Integrable ((box b).indicator fun _ => B) volume :=
    (integrable_indicator_iff (compact b).measurableSet).mpr
      (integrableOn_const (compact b).measure_lt_top.ne)
  refine VectorIntegral.analytic_integral (F := fun v u => restricted A b x (Z v) u)
    (Metric.closedBall_mem_nhds w p) (fun v hv => (integrable A b x (e hv)).aestronglyMeasurable)
    (fun u v hv => ?_) f (fun u v hv => ?_)
  · by_cases s : u ∈ box b
    · simp only [restricted,Set.indicator_of_mem s]
      exact SignalTube.along A _ _ ((SignalWindow.analytic b u).comp d) v (inside b (e hv) s)
    simp only [restricted,Set.indicator_of_notMem s]
    exact differentiableAt_const _
  by_cases s : u ∈ box b
  · simp only [restricted,Set.indicator_of_mem s]
    exact m (v,u) ⟨hv,s⟩
  simp only [restricted,Set.indicator_of_notMem s,norm_zero,le_refl]

theorem identify (s : Gaps) (p : ∀ i, 0 < s i) :
    restricted A b x (axis s) =
      fun u => SignalIntegration.read ht (moved b x s) (u+shift b s) := by
  funext u
  by_cases m : u ∈ box b
  · have e := inside b (z := axis s) (fun i => PacketUniqueness.below (p i)) m
    rw [SignalWindow.vertical] at e
    rw [restricted,Set.indicator_of_mem m,sample,SignalWindow.vertical,
      ← SignalIntegration.axis A e,SignalWindow.moved,TimeShift.restrict]
  rw [restricted,Set.indicator_of_notMem m]
  obtain ⟨i,v⟩ := SignalWindow.outside b m
  refine (SignalIntegration.zero ht _ _ i fun y => ?_).symm
  rw [SignalWindow.moved_apply,Pi.add_apply,add_sub_cancel_right]
  exact v _

theorem euclidean (s : Gaps) (p : ∀ i, 0 < s i) :
    W A b x (axis s) = (SchwingerDefect.connected ht (displaced b x s) : ℂ) := by
  have j := integrable A b x (z := axis s) (fun i => PacketUniqueness.below (p i))
  rw [identify A b x s p] at j
  rw [W,identify A b x s p,SignalIntegration.integrate ht _ (SignalWindow.bounded b x s) _ j,
    SignalWindow.displacement,SchwingerBoxes.translated]

end
end Theory.SignalCompatibility
