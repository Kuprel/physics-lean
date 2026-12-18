import math.WaveImpulse

/-!
# Global smooth Cauchy problem for the three-dimensional wave equation

Only the initial values and first derivatives on the sphere through
the event enter the solution. In particular, data changed strictly
inside the sphere cannot change the signal at its vertex.
-/

namespace Theory.Kirchhoff
noncomputable section
open Retarded MaxwellPotential Electrodynamics Real Set Filter Topology
open scoped ContDiff

variable (s : ℝ) {f g u v : Scalar}

def solution (s : ℝ) (f g : Scalar) := dir T (impulse s f) + impulse s g

structure Solves (s : ℝ) (f g u : Scalar) : Prop where
  regular : ContDiff ℝ ∞ u
  free : wave u = 0
  value : ∀ y, u (s,y) = f (s,y)
  speed : ∀ y, dir T u (s,y) = g (s,y)

theorem wave_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    wave (f + g) = wave f + wave g := by
  rw [← sub_eq_iff_eq_add,← wave_sub (f := f + g) (hf.add hg) hg,add_sub_cancel_right]

theorem solves (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Solves s f g (solution s f g) where
  regular := (smooth_dir T (smooth s hf)).add (smooth s hg)
  free := by
    rw [solution,wave_add (smooth_dir T (smooth s hf)) (smooth s hg),
      wave_dir (smooth s hf),impulse_wave s hf,dir_null,impulse_wave s hg,add_zero]
  value y := by rw [solution,Pi.add_apply,velocity_initial s hf,initial,add_zero]
  speed y := by
    rw [solution,dir_add (smooth_dir T (smooth s hf)) (smooth s hg),
      Pi.add_apply,acceleration_initial s hf,velocity_initial s hg,zero_add]

/-- Both time orientations are covered. At the vertex time this is a singleton. -/
def shell (s : ℝ) (x : Event) := {y : Space | radiusSq (y-x.2) = (x.1-s)^2}

theorem shell_point (x : Event) (p : Plane) :
    (onCone x (x.1-s) p).2 ∈ shell s x := by
  have hv (r : ℝ) : (onCone x r p).2 - x.2 = r • sphere.pos p := by
    simp [onCone,shift,T]
  change radiusSq _ = _
  rw [hv]
  calc
    _ = (x.1-s)^2 * radiusSq (sphere.pos p) := by simp [radiusSq]; ring
    _ = _ := by rw [sphere_radius,mul_one]

theorem shell_time (x : Event) (p : Plane) :
    onCone x (x.1-s) p = (s,(onCone x (x.1-s) p).2) := by
  apply Prod.ext
  · rw [time]
    exact sub_sub_cancel _ _
  · rfl

theorem slice_dir_zero (hf : ContDiff ℝ ∞ f) {y : Space}
    (hz : ∀ᶠ b in 𝓝 y, f (s,b) = 0) {u : Event} (hu : u.1 = 0) :
    dir u f (s,y) = 0 := by
  have h : freeze s f =ᶠ[𝓝 (s,y)] 0 :=
    (continuous_snd.continuousAt (x := (s,y))).eventually hz
  have d := h.fderiv_eq (𝕜 := ℝ)
  have h' : dir u (freeze s f) (s,y) = dir u 0 (s,y) := congrArg (· u) d
  rw [freeze_dir s hf hu,dir_null] at h'
  exact h'

theorem free_formula (hf : ContDiff ℝ ∞ f) (hw : wave f = 0) (x : Event) (r : ℝ) :
    f x = (4*π)⁻¹ * boundary f x r := by
  have h (b : ℝ) : HasDerivAt (boundary f x) 0 b := by
    simpa [hw,source,density] using boundary_deriv hf x b
  have he := is_const_of_deriv_eq_zero (fun b => (h b).differentiableAt)
    (fun b => (h b).deriv) r 0
  rw [he,boundary_zero,inv_mul_cancel_left₀ (by positivity)]

theorem shell_jet_zero (hf : ContDiff ℝ ∞ f) (hw : wave f = 0) (x : Event)
    (hv : ∀ y ∈ shell s x, f (s,y) = 0)
    (hd : ∀ y ∈ shell s x, ∀ u, dir u f (s,y) = 0) :
    f x = 0 := by
  rw [free_formula hf hw x (x.1-s)]
  have he (p) : edge f x (x.1-s) p = 0 := by
    rw [edge,shell_time s x p,hv _ (shell_point s x p),hd _ (shell_point s x p)]
    ring
  simp [boundary,he]

/-- Strong Huygens principle. Agreement near the initial sphere is
enough for the displacement. Agreement on the sphere suffices for speed. -/
theorem huygens (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hw : wave u = wave v) (x : Event)
    (h₀ : ∀ y ∈ shell s x, ∀ᶠ b in 𝓝 y, u (s,b) = v (s,b))
    (h₁ : ∀ y ∈ shell s x, dir T u (s,y) = dir T v (s,y)) :
    u x = v x := by
  have hz (y) (hy : y ∈ shell s x) : ∀ᶠ b in 𝓝 y, (u-v) (s,b) = 0 :=
    (h₀ y hy).mono fun _ h => sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  apply shell_jet_zero s (f := u-v) (hu.sub hv) (by rw [wave_sub hu hv,hw,sub_self]) x
    (fun y hy => (hz y hy).self_of_nhds)
  intro y hy d
  have ht : dir T (u-v) (s,y) = 0 := by
    rw [dir_sub hu hv,Pi.sub_apply,h₁ y hy,sub_self]
  have hs := slice_dir_zero s (f := u-v) (hu.sub hv) (hz y hy) (u := d - d.1 • T)
    (by simp [T])
  simp only [dir,map_sub,map_smul,smul_eq_mul] at ht hs ⊢
  rwa [ht,mul_zero,sub_zero] at hs

theorem unique (hu : Solves s f g u) (hv : Solves s f g v) : u = v := by
  funext x
  exact huygens s hu.regular hv.regular (hu.free.trans hv.free.symm) x
    (fun _ _ => Eventually.of_forall fun y => (hu.value y).trans (hv.value y).symm)
    (fun y _ => (hu.speed y).trans (hv.speed y).symm)

theorem cauchy (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∃! u, Solves s f g u :=
  ⟨_,solves s hf hg,fun _ h => unique s h (solves s hf hg)⟩

end
end Theory.Kirchhoff
