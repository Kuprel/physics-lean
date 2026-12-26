import math.ConicalRadial

/-!
# Smooth spherical solutions with electric and magnetic flux

We use the existing smooth chart on r > 0 and 0 < θ < π. The formulas
extend through the horizons. Within this ansatz the coupled equations
are equivalent to two real integration constants and one magnetic
constraint. Neither the existence of a horizon nor the value of its
area is part of the field equations.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
noncomputable section
open Real Curvature AntiDeSitter
open Schwarzschild (frame frame_commuting sine cosine coshFn constFn)

def sectionScale (L : ℝ) := L^2/4
def magnetic (L : ℝ) := √(3*sectionScale L)
def lapse (L m e r : ℝ) := profile (1/L^2) m e r r⁻¹

abbrev Fn := SmoothFn 4
def R : Fn := expCoord 1 1
def U : Fn := expCoord 1 (-1)
def metricFunction (L m e : ℝ) :=
  profile (constFn (1/L^2)) (constFn m) (constFn e) R U
def strength (e : ℝ) := -(2*constFn e*U^3)

def Spacetime (L : ℝ) (f X : Fn) (P : ℝ) :=
  Equations frame (metric R f (constFn (sectionScale L)) sine)
    (inverse U f (4*constFn (1/L^2)) coshFn) R U (field X 0) (field 0 (constFn P*sine))

variable {L P : ℝ} {f X : Fn}

theorem standard : Schwarzschild.Chart 0 R U sine cosine coshFn frame := by
  simpa [constFn,R,U] using Schwarzschild.ingoing_smooth_chart 0

theorem positive_scale (hL : 0 < L) : 0 < sectionScale L := by unfold sectionScale; positivity

theorem reciprocal (hL : 0 < L) :
    constFn (sectionScale L) * (4*constFn (1/L^2)) = 1 := by
  have a : sectionScale L * (4*(1/L^2)) = 1 := by unfold sectionScale; field_simp
  simpa [constFn,map_ofNat] using congrArg (algebraMap ℝ (SmoothFn 4)) a

theorem ordinary (F : Fn) (h : constant frame F) : ∃ m : ℝ, F = constFn m := by
  refine smooth_constant F fun i => ?_
  have hv := Schwarzschild.frame_chartCoord 0 i i
  rw [ite_eq_left rfl,Schwarzschild.frame_apply] at hv
  exact (IsUnit.of_mul_eq_one _ hv).mul_left_cancel ((h i).trans (mul_zero _).symm)

theorem fixed (x : ℝ) : constant frame (constFn x) :=
  fun _ => Derivation.map_algebraMap _ _

theorem solved (hL : 0 < L) (hm : P^2 = 3*sectionScale L) (m e : ℝ) :
    Spacetime L (metricFunction L m e) (strength e) P := by
  have mag : constFn P ^ 2 = 3 * constFn (sectionScale L) := by
    simpa [constFn,map_ofNat] using congrArg (algebraMap ℝ (SmoothFn 4)) hm
  exact solve standard frame_commuting (fixed _) (fixed _) (fixed _) (fixed _)
    (fixed _) (reciprocal hL) mag

theorem exists_solution (hL : 0 < L) (m e : ℝ) :
    Spacetime L (metricFunction L m e) (strength e) (magnetic L) :=
  solved hL (sq_sqrt (mul_nonneg (by norm_num) (positive_scale hL).le)) m e

theorem classification (hL : 0 < L) (hf : isRadial frame f) (hx : isRadial frame X) :
    Spacetime L f X P ↔ P^2 = 3*sectionScale L ∧
      ∃ m e, f = metricFunction L m e ∧ X = strength e := by
  refine ⟨fun sol => ?_,?_⟩
  · obtain ⟨a,b,Z,eb,chart⟩ := adapted standard frame_commuting
      (fixed (sectionScale L)) hf
    unfold Spacetime at sol
    rw [← eb] at sol
    obtain ⟨mag,hq,hv⟩ := chart.charges (reciprocal hL) hx sol
    rw [eb] at hv
    obtain ⟨q,hq'⟩ := ordinary _ hq
    obtain ⟨v,hv'⟩ := ordinary _ hv
    have hm : P^2 = 3*sectionScale L := by
      rw [← map_ofNat (algebraMap ℝ (SmoothFn 4)) 3] at mag
      have z := congrArg (fun x : Fn => x.val 0) mag
      simpa [constFn] using z
    have ee : -(2*constFn (-q/2)) = constFn q := by
      simpa [constFn,map_ofNat] using congrArg (algebraMap ℝ (SmoothFn 4))
        (show -(2*(-q/2)) = q by ring)
    have vv : 4*constFn (v/4) = constFn v := by
      simpa [constFn,map_ofNat] using congrArg (algebraMap ℝ (SmoothFn 4))
        (show 4*(v/4) = v by ring)
    refine ⟨hm,v/4,-q/2,?_,?_⟩
    · apply four_cancel
      unfold massParameter at hv'
      rw [hq',←ee,←vv] at hv'
      unfold metricFunction profile
      linear_combination -hv'
    · calc
        X = (R*U)^3*X := by rw [standard.radius_unit,one_pow,one_mul]
        _ = (R^3*X)*U^3 := by ring
        _ = strength (-q/2) := by rw [hq',←ee,strength]; ring
  rintro ⟨mag,m,e,rfl,rfl⟩
  exact solved hL mag m e

theorem evaluate (L m e : ℝ) (x : Fin 4 → ℝ) :
    (metricFunction L m e).val x = lapse L m e (R.val x) := by
  simp [metricFunction,lapse,profile,constFn,R,U,expCoord,exp_neg]

theorem all_radii {y : ℝ} (hy : 0 < y) : ∃ x, R.val x = y := by
  exact ⟨![0,log y,0,0],by simp [R,expCoord,exp_log hy]⟩

end
end Theory.ThermalSphere
