import math.CornerSlope

/-!
# Local spectral splitting at the self-dual point

An invariant spectrum can have a corner in its lowest level. A single
observable branch through that level with a nonzero derivative forces
a strict local maximum, with an explicit one-sided linear estimate.
The argument differentiates only the given branch. It allows arbitrary
additional levels and crossings.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Set Filter Topology

variable {S : ℂ → Set ℝ} {f : ℂ → ℝ} {L : Gradient} {c : ℝ}

def branch (S : ℂ → Set ℝ) (f : ℂ → ℝ) :=
  ∀ᶠ z in 𝓝 (0:ℂ), f z ∈ S (point z)

theorem near : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖ < 1 :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))

theorem turn : Tendsto rotate (𝓝 0) (𝓝 0) := by
  have t : Continuous rotate := by unfold rotate; fun_prop
  simpa [rotate] using t.tendsto 0

theorem splitting_below (h : invariant S) (b : branch S f) (d : HasFDerivAt f L 0)
    (k : c < size L/2) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∃ x ∈ S (point z), x ≤ f 0 - c*‖z‖ := by
  have est : ∀ᶠ z in 𝓝 (0:ℂ), f z ≤ f 0 + L z + (size L/2-c)*‖z‖ := by
    filter_upwards [d.isLittleO.bound (sub_pos.mpr k)] with z hz
    simp only [sub_zero,Real.norm_eq_abs] at hz
    linarith only [le_trans (le_abs_self _) hz]
  have q := b.and est
  filter_upwards [near,q,turn.eventually q,(turn.comp turn).eventually q] with z p u v w
  have e : S (point (rotate z)) = S (point z) := orbit h p
  have e' : S (point (rotate (rotate z))) = S (point z) :=
    (orbit h (show ‖rotate z‖ < 1 by rwa [rotation_norm])).trans e
  simp only [Function.comp_apply,rotation_norm,e',e] at v w
  rcases least_slope L z with s|s|s
  · exact ⟨_,u.1,by linarith only [s,u.2]⟩
  · exact ⟨_,v.1,by linarith only [s,v.2]⟩
  exact ⟨_,w.1,by linarith only [s,w.2]⟩

theorem splitting (h : invariant S) (b : branch S f) (d : HasFDerivAt f L 0)
    (k : c < size L/2) :
    ∀ᶠ z in 𝓝 (0:ℂ), (∃ x ∈ S (point z), x ≤ f 0 - c*‖z‖) ∧
      ∃ y ∈ S (point z), f 0 + c*‖z‖ ≤ y := by
  let T := fun τ => {x : ℝ | -x ∈ S τ}
  have u : invariant T := by intro τ p; simp only [T,h τ p]
  have v : branch T (-f) := b.mono fun z a => by simpa [T] using a
  have r : size (-L) = size L := by simp [size]
  refine (splitting_below h b d k).and ?_
  filter_upwards [splitting_below u v d.neg (c := c) (by rwa [r])] with z a
  obtain ⟨x,hx,w⟩ := a
  exact ⟨-x,hx,by simp only [Pi.neg_apply] at w; linarith⟩

theorem local_drop (h : invariant S) (b : branch S f) (d : HasFDerivAt f L 0)
    (k : c < size L/2) :
    ∀ᶠ τ in 𝓝 corner, ∀ x, IsLeast (S τ) x → x ≤ f 0 - c*‖coord τ‖ := by
  have l : Tendsto coord (𝓝 corner) (𝓝 0) := by
    rw [← at_corner]
    exact (coord_continuous in_chamber.1).tendsto
  have p : ∀ᶠ τ in 𝓝 corner, 0 < τ.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds in_chamber.1)
  filter_upwards [p,l.eventually (splitting_below h b d k)] with τ pτ u x hx
  obtain ⟨y,hy,a⟩ := u
  rw [recover pτ] at hy
  exact (hx.2 hy).trans a

theorem mixed_maximum (h : invariant S) (b : branch S f) (d : HasFDerivAt f L 0)
    (n : L ≠ 0) (ground : IsLeast (S corner) (f 0)) :
    ∃ a, IsLeast (S corner) a ∧
      ∀ᶠ τ in 𝓝[≠] corner, ∀ x, IsLeast (S τ) x → x < a := by
  refine ⟨f 0,ground,?_⟩
  have k := size_pos n
  have u := local_drop h b d (show size L/4 < size L/2 by linarith)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds u,
    eventually_nhdsWithin_of_eventually_nhds
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds in_chamber.1))]
    with τ ne drop p x hx
  have nz : coord τ ≠ 0 := by
    intro z
    have r := recover p
    rw [z,at_center] at r
    exact ne r.symm
  exact (drop x hx).trans_lt (sub_lt_self _ (mul_pos (by positivity) (norm_pos_iff.mpr nz)))

/-- Conversely, a differentiable invariant level must be stationary.
This includes a differentiable minimum which changes labels. -/
theorem stationary (d : HasFDerivAt f L 0)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), f (rotate z) = f z) : L = 0 := by
  let R : ℂ →L[ℝ] ℂ := (-corner) • ContinuousLinearMap.id ℝ ℂ
  have z : R 0 = 0 := map_zero _
  have l : HasFDerivAt f L (R 0) := z.symm ▸ d
  have r : HasFDerivAt (f ∘ R) L 0 := d.congr_of_eventuallyEq h
  have e := (l.comp 0 R.hasFDerivAt).unique r
  have eq (w : ℂ) : L (rotate w) = L w :=
    congrArg (fun k : Gradient => k w) e
  apply ContinuousLinearMap.ext
  intro w
  have a := linear_sum L w
  rw [eq (rotate w),eq w] at a
  change L w = 0
  linarith

end
end Theory.SelfDualCorner
