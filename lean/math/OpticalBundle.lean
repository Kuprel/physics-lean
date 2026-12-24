import math.OpticalSignature
import math.OpticalScreen
import math.FirstCaustic

/-!
# A field-derived null ray bundle and its deviation equation
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

open OpticalPhase MaxwellOptics

namespace Chart
variable (C : Chart) {S : Fn} {A : ℕ → Two} {N : ℕ}

structure RegularLeading (S : Fn) (F : Two) : Prop where
  normal : ∀ x, sample x ∘ grad (smoothD 4) S ≠ 0
  field : ∀ x, F.map (sample x) ≠ 0

structure OpticalLaws (S : Fn) (F : Two) : Prop where
  null : let k := grad (smoothD 4) S
         OpticalPhase.pair C.q k k = 0
  geodesic : let k := grad (smoothD 4) S
             ∀ d, along (smoothD 4) C.conn C.q k k d = 0
  transport : let k := grad (smoothD 4) S
              ∃ a R, F = wedge k a ∧ (∀ x, 0 < sample x (intensity C.q a)) ∧
                covDiv (smoothD 4) C.conn C.q (intensity C.q a • k) = 0 ∧
                R * R * intensity C.q a = 1 ∧ OpticalPhase.pair C.q k (R • a) = 0 ∧
                OpticalPhase.pair C.q (R • a) (R • a) = -1 ∧
                ∀ v : Fn, ParallelMod (smoothD 4) C.conn C.q k (R • a + v • k)

theorem leading (h : C.Matching S A (N+1)) (h0 : RegularLeading S (A 0)) :
    C.OpticalLaws S (A 0) := by
  obtain ⟨hn,hg,hp⟩ := smooth_optics C.torsion C.symmetric C.inv C.metric C.lorentz S
    (C.time_regular h.first h0.normal h0.field) h0.field h.first (h.steps 0 (by omega))
  exact ⟨hn,hg,hp⟩

open GeodesicVariation RayScreens
variable (Y : Vec 4) (P E : RayScreens.Frame)

def ray (s : ℝ) : Retarded.Event :=
  let x := coords Y (RayScreens.axis s)
  (x 0,fun i => x i.succ)

theorem point_ray (s) : point (ray Y s) = coords Y (RayScreens.axis s) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  simp [point_apply,ray]

theorem ray_continuous : Continuous (ray Y) := by
  exact ((continuous_iff_continuousAt.mpr fun s =>
    (RayScreens.derivative (Y 0) s).continuousAt).prodMk
    (continuous_pi fun i => continuous_iff_continuousAt.mpr fun s =>
      (RayScreens.derivative (Y i.succ) s).continuousAt))

/-- The screen library uses positive spatial signature. Reversing both
metric signs preserves the connection and stationarity. -/
theorem screen_conn : leviCivita (smoothD 4) (-C.g) (-C.q) = C.conn := by
  have hm : Compatible (smoothD 4) C.conn (-C.g) := by
    intro i
    rw [dMat_neg,C.metric i,Matrix.mul_neg,Matrix.neg_mul,neg_add]
  exact (funext (leviCivita_unique _ _ _ _ (by rw [transpose_neg,C.symmetric])
    (by rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,C.inv]) C.torsion hm)).symm

open MetricMotion in
theorem negative_stationary (h : Stationary Y C.g) : Stationary Y (-C.g) := by
  have e : momentum Y (-C.g) = -momentum Y C.g := by
    rw [momentum,momentum,Matrix.map_neg _ (map_neg _),neg_mulVec]
  have f (i) : metricGradient Y (-C.g) i = -metricGradient Y C.g i := by
    rw [metricGradient,metricGradient,dMat_neg,Matrix.map_neg _ (map_neg _),neg_mulVec,
      dotProduct_neg]
  intro u i a b hab
  simp only [e,Pi.neg_apply,f,smul_neg,path,map_neg,mul_neg,← neg_add,
    intervalIntegral.integral_neg,neg_eq_zero]
  exact h u i a b hab

/-- This uses the field equations for F, without a potential. -/
theorem deviation {F : Two} (h : C.OpticalLaws S F)
    (hf : OpticalScreen.Follows Y C.g (grad (smoothD 4) S))
    (cut : ∀ j, atParam (RayScreens.axis 0)
      (NullScreens.pair Y (-C.g) (separation Y j) (GeodesicVariation.diff 0 Y)) = 0)
    (t : ℝ) (hc : NullScreens.calibrated Y (-C.g) P E t)
    (dual : ∀ i, P i = E i ᵥ* (-C.g).map (pull Y))
    (tr : Transport Y C.conn P t) :
    Raychaudhuri.Deviation (J Y P) (V Y C.conn P) (K Y C.conn E (-C.g)) t := by
  let v := grad (smoothD 4) S
  have stat := OpticalScreen.stationary Y C.g C.q v C.symmetric C.inv hf h.geodesic
  have law := NullScreens.deviation_from_cut Y (-C.g) (-C.q)
    (by rw [transpose_neg,C.symmetric]) (by rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,C.inv])
    (C.negative_stationary Y stat)
  rw [C.screen_conn] at law
  refine law ?_ cut P E t hc dual tr
  intro u _
  rw [NullScreens.pair,Matrix.map_neg _ (map_neg _),neg_mulVec,dotProduct_neg,
    map_neg,neg_eq_zero]
  change atParam u (GeodesicVariation.diff 0 Y ⬝ᵥ MetricMotion.momentum Y C.g) = 0
  rw [show MetricMotion.momentum Y C.g = _ from hf]
  change atParam u (∑ i, GeodesicVariation.diff 0 Y i * pull Y (v i)) = 0
  rw [← OpticalScreen.along_family Y C.g C.q v C.symmetric C.inv hf v,
    show OpticalPhase.pair C.q v v = 0 from h.null,map_zero,map_zero]

end Chart

end
end Theory.WKB
