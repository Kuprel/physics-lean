import math.WaveTides
import math.RayContinuation

/-!
# The central null geodesic of an exact radiation wave

All connection coefficients vanish on the central line in the given
coordinates. The two constant transverse vectors are parallel and
orthonormal there. Projecting the actual metric curvature onto that
screen gives the tidal matrix computed from the wave profiles.
-/

namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Curvature Matrix RayTransport Raychaudhuri
open AntiDeSitter (coord)

def tangent : Pt := Pi.single 0 1
def crossAxis (i : Fin 2) : Pt := Pi.single i.succ.succ 1

theorem axis_deriv (t : ℝ) : HasDerivAt axis tangent t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hasDerivAt_id' t
  all_goals exact hasDerivAt_const t (0:ℝ)

theorem point_ev (x : Pt) : ev x = point x := rfl

theorem axis_second (t : ℝ) : point (axis t) (coord 2) = 0 := rfl
theorem axis_third (t : ℝ) : point (axis t) (coord 3) = 0 := rfl

variable (a b p q : Profile) (κ : ℝ)
local notation "W" => coupled a b p q κ

theorem central_height (t : ℝ) : point (axis t) (W).H = 0 := by
  simp [coupled,shape,radial,axis_second,axis_third]

theorem central_slope (t : ℝ) (i : Fin 4) : point (axis t) ((W).δ i (W).H) = 0 := by
  simp [coupled,shape,radial,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_smul,
    axis_second,axis_third]

theorem central_metric (t : ℝ) : atPoint (W).patch.g (axis t) = metric (0 : ℝ) := by
  change (metric (W).H).map (ev (axis t)) = _
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [metric,point_ev,central_height]

theorem central_null (t : ℝ) :
    pair (atPoint (W).patch.g (axis t)) tangent tangent = 0 := by
  rw [central_metric]
  simp [pair,tangent,metric,mulVec,dotProduct,Pi.single_apply]

theorem central_screen (t : ℝ) (i k : Fin 2) :
    pair (atPoint (W).patch.g (axis t)) tangent (crossAxis i) = 0 ∧
    pair (atPoint (W).patch.g (axis t)) (crossAxis i) (crossAxis k) =
      if i = k then 1 else 0 := by
  rw [central_metric]
  fin_cases i <;> fin_cases k <;>
    simp [pair,tangent,crossAxis,metric,mulVec,dotProduct,Pi.single_apply]

theorem central_connection (t : ℝ) (u : Pt) :
    RayTransport.connection (W).patch.connection (axis t) u = 0 := by
  rw [(W).connection,RayTransport.connection]
  apply Finset.sum_eq_zero
  intro i _
  suffices atPoint ((W).symbols i) (axis t) = 0 by rw [this,smul_zero]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [atPoint,symbols,block,point_ev,apply_ite (point (axis t)),central_slope]

theorem generator {L : ℝ} (h : 0 ≤ L) :
    RayBundle.Generator (W).patch.connection axis (fun _ => tangent) L where
  length := h
  position t _ := axis_deriv t
  geodesic t _ := by
    rw [central_connection,zero_mulVec,neg_zero]
    exact hasDerivAt_const t tangent

theorem central_parallel (v : Pt) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => v)
      (-(RayTransport.connection (W).patch.connection (axis t) tangent *ᵥ v)) t := by
  rw [central_connection,zero_mulVec,neg_zero]
  exact hasDerivAt_const t v

theorem tidal_symmetric (t : ℝ) : (tides W t).IsSymm := by
  rw [tidal_formula]
  apply Matrix.IsSymm.ext
  intro i k
  fin_cases i <;> fin_cases k <;> rfl

theorem projected (t : ℝ) :
    screenTidal (rm (W).patch.g (W).patch.connection (axis t)) tangent crossAxis = tides W t := by
  ext i k
  simp [screenTidal,tidalForm,crossAxis,tangent,Pi.single_apply,mul_ite,ite_mul]
  change ev (axis t) ((metric (W).H * curvature (smoothD 4) (W).patch.connection
    k.succ.succ 0) i.succ.succ 0) = _
  refine Eq.trans (b := tides W t k i) ?_ ((tidal_symmetric a b p q κ t).apply i k)
  fin_cases i <;>
    simp [metric,Matrix.mul_apply,Fin.sum_univ_four,point_ev,tides,coupled]

end
end Theory.EinsteinGeometry.Wave
