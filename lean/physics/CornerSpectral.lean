import physics.CornerOrbit

/-!
# Witnesses to a strict local scalar maximum

A downward quadratic envelope suffices even if other levels cross the
chosen level, or if the spectrum has no smooth lowest branch.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Filter Topology Set

variable {S : ℂ → Set ℝ} {f : ℂ → ℝ} {H : Hessian} {c : ℝ}

theorem envelope_mem (h : invariant S) (b : branch S f) : branch S (envelope f) := by
  filter_upwards [near,b,turn.eventually b,(turn.comp turn).eventually b] with z p a u v
  have e : S (point (rotate z)) = S (point z) := orbit h p
  have r : S (point (rotate (rotate z))) = S (point z) :=
    (orbit h (show ‖rotate z‖ < 1 by rwa [rotation_norm])).trans e
  simp only [Function.comp_apply,r,e] at u v
  unfold envelope
  simp only [min_def]
  split_ifs <;> assumption

theorem second_bound (h : invariant S) (b : branch S f) (d : Second f H)
    (s : fderiv ℝ f 0 = 0) (k : c < -curvature H) :
    ∀ᶠ τ in 𝓝 corner, ∃ x ∈ S τ, x ≤ f 0 - c*‖coord τ‖^2 := by
  have l : Tendsto coord (𝓝 corner) (𝓝 0) := by
    rw [← at_corner]
    exact (coord_continuous in_chamber.1).tendsto
  have e := l.eventually ((envelope_mem h b).and (d.sufficient s k))
  filter_upwards [e,Complex.continuous_im.continuousAt.eventually (lt_mem_nhds in_chamber.1)]
    with τ a p
  rw [recover p] at a
  exact ⟨_,a⟩

def localWitness (S : ℂ → Set ℝ) (a : ℝ) :=
  ∀ᶠ τ in 𝓝[≠] corner, ∃ x ∈ S τ, x < a

theorem first_witness (h : invariant S) (b : branch S f)
    {L : Gradient} (d : HasFDerivAt f L 0) (n : L ≠ 0) : localWitness S (f 0) := by
  have k := size_pos n
  have l : Tendsto coord (𝓝 corner) (𝓝 0) := by
    rw [← at_corner]
    exact (coord_continuous in_chamber.1).tendsto
  have w := l.eventually (splitting_below h b d (show size L/4 < size L/2 by linarith))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds w,
    eventually_nhdsWithin_of_eventually_nhds
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds in_chamber.1))]
    with τ ne drop p
  obtain ⟨x,u,v⟩ := drop
  have nz : coord τ ≠ 0 := by
    intro z
    have r := recover p
    rw [z,at_center] at r
    exact ne r.symm
  rw [recover p] at u
  exact ⟨x,u,v.trans_lt (sub_lt_self _ (mul_pos (by positivity) (norm_pos_iff.mpr nz)))⟩

theorem second_witness (h : invariant S) (b : branch S f) (d : Second f H)
    (k : curvature H < 0) : localWitness S (f 0) := by
  by_cases n : fderiv ℝ f 0 = 0
  · have w := second_bound h b d n (show -curvature H/2 < -curvature H by linarith)
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds w,
      eventually_nhdsWithin_of_eventually_nhds
        (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds in_chamber.1))]
      with τ ne drop p
    obtain ⟨x,u,v⟩ := drop
    have nz : coord τ ≠ 0 := by
      intro z
      have r := recover p
      rw [z,at_center] at r
      exact ne r.symm
    exact ⟨x,u,v.trans_lt (sub_lt_self _ (mul_pos (by linarith) (pow_pos (norm_pos_iff.mpr nz) 2)))⟩
  exact first_witness h b d.first.self_of_nhds.hasFDerivAt n

theorem trace_witness (h : invariant S) (b : branch S f) (d : Second f H)
    (k : H 1 1 + H Complex.I Complex.I < 0) : localWitness S (f 0) := by
  apply second_witness h b d
  unfold curvature radial
  have p : 0 ≤ size (anisotropy H) := Real.sqrt_nonneg _
  linarith only [k,p]

end
end Theory.SelfDualCorner
