import math.DrivenWave
import math.MaxwellConstraints

/-!
# First-order Maxwell evolution from three wave potentials

Let U and V be vector waves and P a scalar wave. The longitudinal
parts are fixed by the two divergence identities. This yields both
curl equations with the correct sign of the current and both Gauss
laws. The identities will be proved for explicit spherical integrals.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded Poynting MaxwellPotential Kirchhoff
open scoped ContDiff

def electricPart (U V : Field) (P : Scalar) := diff T U + rot V - grad P
def magneticPart (U V : Field) := diff T V - rot U

variable {U V j : Field} {P ρ : Scalar}

theorem regular_grad (hp : ContDiff ℝ ∞ P) : Regular (grad P) :=
  fun _ => smooth_dir _ hp

theorem time_grad (hp : ContDiff ℝ ∞ P) : diff T (grad P) = grad (dir T P) :=
  funext fun _ => commute hp _ _

theorem double_rot (hu : Regular U) (hj : ∀ i, wave (U i) = -j i) :
    diff T (diff T U) = grad (div U) - rot (rot U) - j := by
  funext i
  have h := hj i
  rw [wave_eq] at h
  change dir T (dir T (U i)) = dir (axis i) (div U) - rot (rot U) i - j i
  rw [rot_rot hu,sub_sub_cancel]
  exact sub_eq_iff_eq_add.mp h |>.trans (by abel)

theorem vector_solution (hu : Regular U) (hv : Regular V) (hp : ContDiff ℝ ∞ P)
    (hj : ∀ i, wave (U i) = -j i) (hw : ∀ i, wave (V i) = 0) (hr : wave P = ρ)
    (hc : div U = dir T P) (hz : div V = 0) :
    MaxwellLaws (electricPart U V P) (magneticPart U V) j ρ := by
  have he := ((hu.diff T).add hv.rot).sub (regular_grad hp)
  have hb := (hv.diff T).sub hu.rot
  have ea : diff T (electricPart U V P) = rot (magneticPart U V) - j := by
    rw [electricPart,magneticPart,diff_sub ((hu.diff T).add hv.rot) (regular_grad hp),
      diff_add (hu.diff T) hv.rot,double_rot hu hj,diff_rot hv,time_grad hp,
      rot_sub (hv.diff T) hu.rot,hc]
    abel
  have mb : diff T (magneticPart U V) = -rot (electricPart U V P) := by
    have h0 : grad (0 : Scalar) = 0 := funext fun _ => dir_null _
    rw [electricPart,magneticPart,diff_sub (hv.diff T) hu.rot,diff_rot hu,
      double_rot (j := 0) hv (by simpa using hw),hz,h0,
      rot_sub ((hu.diff T).add hv.rot) (regular_grad hp),
      rot_add (hu.diff T) hv.rot,rot_grad hp]
    abel
  refine ⟨⟨he,hb,?_,fun x i => congrFun (congrFun mb i) x,?_⟩,?_,?_⟩
  · intro i
    have w : j i = -wave (U i) := by rw [hj,neg_neg]
    rw [w]
    exact (smooth_wave (hu i)).continuous.neg
  · intro x i
    simpa only [one_mul,inv_one,Pi.sub_apply,diff] using congrFun (congrFun ea i) x
  · rw [electricPart,div_sub ((hu.diff T).add hv.rot) (regular_grad hp),
      div_add (hu.diff T) hv.rot,div_rot hv,add_zero,← dir_div hu,hc,
      ← hr,wave_eq]
    rfl
  · rw [magneticPart,div_sub (hv.diff T) hu.rot,div_rot hu,sub_zero,← dir_div hv,hz,dir_null]

theorem drive_add (s : ℝ) {f g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    drive s (f+g) = drive s f + drive s g := by
  rw [← sub_eq_iff_eq_add,← drive_sub s (f := f+g) (hf.add hg) hg,add_sub_cancel_right]

def impulses (s : ℝ) (W : Field) : Field := fun i => impulse s (W i)
def drives (s : ℝ) (W : Field) : Field := fun i => drive s (W i)

variable (s : ℝ)

theorem regular_impulses (hu : Regular U) : Regular (impulses s U) :=
  fun i => smooth s (hu i)

theorem regular_drives (hu : Regular U) : Regular (drives s U) :=
  fun i => drive_smooth s (hu i)

theorem div_impulses (hu : Regular U) :
    div (impulses s U) = impulse s (div U) := by
  have h (i) := smooth_dir (axis i) (hu i)
  have d (i) := Kirchhoff.spatial s (hu i) (u := axis i) rfl
  rw [div,div,Fin.sum_univ_three,Fin.sum_univ_three,
    impulse_add s (f := dir (axis 0) (U 0) + dir (axis 1) (U 1)) ((h 0).add (h 1)) (h 2),
    impulse_add s (h 0) (h 1)]
  simp only [impulses,d]

theorem div_drives (hu : Regular U) :
    div (drives s U) = drive s (div U) := by
  have h (i) := smooth_dir (axis i) (hu i)
  have d (i) := drive_space s (hu i) (u := axis i) rfl
  rw [div,div,Fin.sum_univ_three,Fin.sum_univ_three,
    drive_add s (f := dir (axis 0) (U 0) + dir (axis 1) (U 1)) ((h 0).add (h 1)) (h 2),
    drive_add s (h 0) (h 1)]
  simp only [drives,d]

theorem impulse_congr {f g : Scalar} (h : ∀ y, f (s,y) = g (s,y)) :
    impulse s f = impulse s g :=
  congrArg (radial s) (show freeze s f = freeze s g from funext fun x => h x.2)

theorem longitudinal (hu : Regular U) (hj : Regular j) (hρ : ContDiff ℝ ∞ ρ)
    (he : ∀ y, div U (s,y) = ρ (s,y)) (hc : dir T ρ + div j = 0) :
    div (impulses s U - drives s j) = dir T (drive s ρ) := by
  have h : drive s (dir T ρ) + drive s (div j) = 0 := by
    rw [← drive_add s (smooth_dir T hρ) hj.div,hc,drive_zero]
  rw [div_sub (regular_impulses s hu) (regular_drives s hj),div_impulses s hu,
    div_drives s hj,impulse_congr s he,drive_time s hρ,eq_neg_of_add_eq_zero_left h]
  abel

end
end Theory.Electrodynamics
