import math.PhotonShell
import math.LightMeasure

/-!
# The photon chart covers the light cone up to a null set

The first coordinate is the azimuth in turns. The other two coordinates
are the positive null coordinates (energy ± longitudinal momentum)/2.
Polar coordinates on the negative transverse pair put the branch cut
at zero turns. The missed half-plane has zero spatial volume.
-/
namespace Theory.MaxwellReadings.PhotonCone
noncomputable section
open MeasureTheory Real Set Wigner LightMeasure

def split : Momentum ≃ᵐ Point :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    MeasurableEquiv.prodComm).trans (MeasurableEquiv.finTwoArrow.prodCongr
      (MeasurableEquiv.refl ℝ))

theorem normalized : MeasurePreserving split :=
  ((volume_preserving_finTwoArrow ℝ).prod (MeasurePreserving.id volume)).comp
    (Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove
      (fun _ : Fin 3 => ℝ) 0))

theorem split_eq (x : Momentum) : split x = ((x 1,x 2),x 0) := rfl

def patch : Set Momentum := split ⁻¹' chart
def into (x : Momentum) := spatial (cone (split x))
def radius (x : Momentum) := √(4 * x 1 * x 2)
def angle (x : Momentum) := 2 * π * x 0

theorem coords (x : Momentum) :
    into x = ![radius x * cos (angle x),radius x * sin (angle x),x 1 - x 2] := by
  simp [into,spatial,cone,split_eq,MassiveModes.momentum,radius,angle,SpinorPackets.angle]

theorem patch_iff (x : Momentum) : x ∈ patch ↔
    (0 < x 1 ∧ 0 < x 2) ∧ 0 < x 0 ∧ x 0 < 1 := Iff.rfl

theorem patch_measurable : MeasurableSet patch :=
  ((measurableSet_Ioi.prod measurableSet_Ioi).prod measurableSet_Ioo).preimage split.measurable

variable {x y : Momentum}

theorem in_region (h : x ∈ patch) : (split x).1 ∈ MassiveModes.region 0 := by
  obtain ⟨⟨hu,hv⟩,_⟩ := (patch_iff _).mp h
  refine ⟨hu,hv,?_⟩
  change (0:ℝ)^2 < 4*x 1*x 2
  rw [zero_pow (by decide)]
  positivity

theorem energy (h : x ∈ patch) : energyOf 0 (into x) = x 1 + x 2 :=
  (Shell.energy_eq (MassiveModes.shell (in_region h) (SpinorPackets.angle (split x)))).symm

theorem maps (h : x ∈ patch) : into x ∈ LightMeasure.domain :=
  LightMeasure.mem (MassiveModes.shell (in_region h) (SpinorPackets.angle (split x)))

theorem shell (h : x ∈ patch) : (LightMeasure.point (into x)).momentum = cone (split x) := by
  let p := MassiveModes.shell (in_region h) (SpinorPackets.angle (split x))
  exact congrArg Shell.momentum (LightMeasure.recover p)

theorem radius_pos (h : x ∈ patch) : 0 < radius x := by
  obtain ⟨⟨hu,hv⟩,_⟩ := (patch_iff _).mp h
  unfold radius
  positivity

def polar (x : Momentum) := (radius x,angle x - π)

theorem target (h : x ∈ patch) : polar x ∈ polarCoord.target := by
  obtain ⟨_,ha,hb⟩ := (patch_iff _).mp h
  refine ⟨radius_pos h,?_⟩
  change -π < 2*π*x 0 - π ∧ 2*π*x 0 - π < π
  constructor <;> nlinarith [pi_pos,mul_pos pi_pos ha,mul_lt_mul_of_pos_left hb pi_pos]

theorem transverse (x : Momentum) : polarCoord.symm (polar x) = (-(into x 0),-(into x 1)) := by
  simp [polar,polarCoord_symm_apply,coords,Real.cos_sub_pi,Real.sin_sub_pi]

theorem injective : InjOn into patch := by
  intro x hx y hy e
  have ht := polarCoord.symm.injOn (target hx) (target hy)
    (by rw [transverse,transverse,e])
  have a : 2*π*x 0 - π = 2*π*y 0 - π := congrArg Prod.snd ht
  have t := mul_left_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity) (sub_left_inj.mp a)
  have s := (energy hx).symm.trans ((congrArg (energyOf 0) e).trans (energy hy))
  have d : x 1 - x 2 = y 1 - y 2 := congrFun e 2
  funext i
  fin_cases i <;> simp <;> linarith

theorem onto {v : Momentum} (hy : v 1 ≠ 0) : v ∈ into '' patch := by
  let E := energyOf 0 v
  let θ := (polarCoord (-(v 0),-(v 1))).2
  have src : (-(v 0),-(v 1)) ∈ polarCoord.source := Or.inr (neg_ne_zero.mpr hy)
  have range : -π < θ ∧ θ < π := (polarCoord.map_source src).2
  have sq : E^2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [E,energyOf_sq]
  have ge : 0 ≤ E := Real.sqrt_nonneg _
  have le : |v 2| < E := by
    nlinarith [sq_pos_of_ne_zero hy,sq_abs (v 2),sq_nonneg (v 0),abs_nonneg (v 2)]
  have lt := abs_lt.mp le
  let x : Momentum := ![(θ+π)/(2*π),(E+v 2)/2,(E-v 2)/2]
  have hx : x ∈ patch := by
    rw [patch_iff]
    change (0 < (E+v 2)/2 ∧ 0 < (E-v 2)/2) ∧ 0 < (θ+π)/(2*π) ∧ (θ+π)/(2*π) < 1
    have hπ : 0 < 2*π := by positivity
    exact ⟨⟨by linarith,by linarith⟩,div_pos (by linarith) hπ,
      (div_lt_one hπ).mpr (by linarith)⟩
  have p : polar x = polarCoord (-(v 0),-(v 1)) := by
    apply Prod.ext
    · change √(4*((E+v 2)/2)*((E-v 2)/2)) = √((-(v 0))^2 + (-(v 1))^2)
      congr 1
      nlinarith
    · change 2*π*((θ+π)/(2*π)) - π = θ
      rw [mul_div_cancel₀ _ (by positivity),add_sub_cancel_right]
  have eq := transverse x
  rw [p,polarCoord.left_inv src] at eq
  refine ⟨x,hx,?_⟩
  have e0 : into x 0 = v 0 := (neg_inj.mp (congrArg Prod.fst eq)).symm
  have e1 : into x 1 = v 1 := (neg_inj.mp (congrArg Prod.snd eq)).symm
  have e2 : into x 2 = v 2 := by
    change (E+v 2)/2 - (E-v 2)/2 = v 2
    ring
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

theorem off_meridian : ∀ᵐ v : Momentum ∂volume, v 1 ≠ 0 := by
  let F : Momentum →ₗ[ℝ] ℝ := LinearMap.proj 1
  have h : volume (LinearMap.ker F : Set Momentum) = 0 := by
    apply Measure.addHaar_submodule
    rw [Ne,LinearMap.ker_eq_top]
    intro e
    have a : (1 : ℝ) = 0 := DFunLike.congr_fun e (fun _ => 1)
    exact one_ne_zero a
  have nz : ∀ᵐ v : Momentum ∂volume, v 1 ≠ 0 := by
    simp only [ae_iff,ne_eq,not_not]
    exact h
  exact nz

theorem cover : into '' patch =ᵐ[volume] LightMeasure.domain := by
  have nz := off_meridian
  filter_upwards [nz] with v hv
  apply propext
  exact ⟨by rintro ⟨x,hx,rfl⟩;exact maps hx,fun _ => onto hv⟩

end
end Theory.MaxwellReadings.PhotonCone
