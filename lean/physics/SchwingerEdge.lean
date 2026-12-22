import math.SchwingerEdge
import physics.SchwingerSignal

/-!
# Tempered boundary values for the relative spacetime displacement

Test time and space together. The bound on the matrix elements is
uniform down to the real axis and requires no minimum support width.
A compact smooth test detects the connected distribution in any
open real-time interval, arbitrarily close to zero spatial translation.
-/
namespace Theory.SchwingerEdge
open Filter Topology MeasureTheory
open BulkDistribution (Plane)
open SmearFourth (Weak)
open SchwingerSpace (space flow)
open SchwingerClock (time)
open SchwingerSpatial (momentumFlow)
open SchwingerSignal (left subtracted)
open scoped SchwartzMap InnerProductSpace ContDiff
noncomputable section

variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)
local notation "U" => SchwingerSpatial.translate ht hs

def functional (x y : space ht hs) : Distribution :=
  (exists_test U (SchwingerSpatial.strong ht hs) x y).choose

theorem evaluate (x y : space ht hs) (p : Test) :
    functional ht hs x y p = ∫ a, p a * ⟪x,U a y⟫_ℂ :=
  (exists_test U (SchwingerSpatial.strong ht hs) x y).choose_spec p

theorem boundary (x y : space ht hs) (p : Test) :
    Tendsto (fun s : ℝ => ∫ a : Plane, p a *
      SchwingerClock.W ht hs x ((momentumFlow ht hs).U a.2 y) ((a.1:ℂ) - s*Complex.I))
      (𝓝[>] 0) (𝓝 (functional ht hs x y p)) := by
  rw [evaluate]
  refine (dominated U (SchwingerSpatial.strong ht hs) (flow ht hs)
    (SchwingerSpace.contraction ht hs) x y p).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  refine integral_congr_ae (Eventually.of_forall fun a => congrArg (p a * ·) ?_)
  exact ((SchwingerSignal.along (flow ht hs) (time ht hs) x
    ((momentumFlow ht hs).U a.2 y) a.1 s).trans
    (congrArg (fun v => ⟪x,(time ht hs).U a.1 v⟫_ℂ)
      (SchwingerSpatial.heat_commutes ht hs a.2 (show 0 < s from hs').le y))).symm

def connected (b : SchwingerBoxes.Split) (c : ℝ) :=
  functional ht hs (left ht hs b) ((flow ht hs).T c (subtracted ht hs b))

/-- There is a single depth for which every time interval and every
neighborhood of the spatial origin admit a detecting compact test. -/
def Detected (b : SchwingerBoxes.Split) :=
  ∃ c : ℝ, 0 < c ∧ SchwingerDefect.connected ht (SchwingerSignal.moved b (c,0)) < 0 ∧
    ∀ u v : ℝ, u < v → ∀ δ : ℝ, 0 < δ → ∃ p : Test, HasCompactSupport ⇑p ∧
      tsupport ⇑p ⊆ Set.Ioo u v ×ˢ Set.Ioo (-δ) δ ∧ connected ht hs b c p ≠ 0

theorem detected {b : SchwingerBoxes.Split} (s : SchwingerSignal.Signal ht hs b) :
    Detected ht hs b := by
  obtain ⟨c,h,g,a⟩ := s.persists
  refine ⟨c,h,g,fun u v q δ d => ?_⟩
  obtain ⟨w,i,n⟩ := a u v q
  let y := (flow ht hs).T c (subtracted ht hs b)
  have e : Continuous (fun z => ⟪left ht hs b,SchwingerSpatial.translate ht hs z y⟫_ℂ) :=
    continuous_const.inner (SchwingerSpatial.strong ht hs y)
  exact local_test e (evaluate ht hs (left ht hs b) y) (isOpen_Ioo.prod isOpen_Ioo)
    (x := (w,0)) ⟨i,neg_lt_zero.mpr d,d⟩ n

end
end Theory.SchwingerEdge
