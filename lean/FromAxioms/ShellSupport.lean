import FromAxioms.ShellVacuum

/-!
# Exact Fourier support of the massive free two-point distribution
-/
namespace FromAxioms.PeriodicVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open MomentumEndpoint

theorem energy_pos {m : ℝ} (hm : 0 < m) (k : K) : 0 < energy m k := by
  unfold energy
  positivity

theorem shell_closed (m : ℝ) : IsClosed (massShell m) := by
  have h : massShell m = {z : Mom | energy m z.1 = z.2} := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      rfl
    · exact fun he => ⟨z.1,Prod.ext rfl he⟩
  rw [h]
  exact isClosed_eq ((continuous_energy m).comp continuous_fst) continuous_snd

def support (W : Test →L[ℂ] ℂ) : Set Mom :=
  {z | ∀ U ∈ 𝓝 z, ∃ f : Test, tsupport f ⊆ U ∧ W f ≠ 0}

theorem shell_exact {m : ℝ} (hm : 0 < m) : support (twoPoint m) = massShell m := by
  apply Subset.antisymm
  · intro z hz
    by_contra hn
    obtain ⟨f,hf,hg⟩ := hz _ ((shell_closed m).isOpen_compl.mem_nhds hn)
    exact hg (shell_support _ f fun x hx => by
      by_contra hu
      exact hf (subset_tsupport _ hu) hx)
  · rintro _ ⟨k,rfl⟩ U hU
    obtain ⟨f,hf,hc,hd,hb,hk⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
    let F : Test := (hc.smul_right (f' := fun _ => (1:ℂ))).toSchwartzMap (hd.smul contDiff_const)
    refine ⟨F,(tsupport_smul_subset_left f (fun _ => (1:ℂ))).trans hf,?_⟩
    let w : K → ℝ := fun p => (2 * energy m p)⁻¹ * f (onShell m p)
    have he : (fun p => RCLike.re (value m F p)) = w := by
      funext p
      change ((2 * energy m p)⁻¹ • (f (onShell m p) • (1:ℂ))).re = _
      simp [w]
    have hi := (value_int m F).re
    have hv := integral_re (value_int m F)
    rw [he] at hi hv
    have hn : 0 ≤ w := fun p => mul_nonneg (by have := energy_pos hm p; positivity)
      (hb (mem_range_self _)).1
    have hc' : Continuous w :=
      ((continuous_const (y := (2:ℝ))).mul (continuous_energy m)).inv₀ (fun p =>
        mul_ne_zero two_ne_zero (energy_pos hm p).ne') |>.mul (hd.continuous.comp
          (continuous_id.prodMk (continuous_energy m)))
    have hp : 0 < ∫ p, w p := by
      apply (integral_pos_iff_support_of_nonneg hn hi).mpr
      refine hc'.isOpen_support.measure_pos _ ⟨k,?_⟩
      rw [Function.mem_support]
      dsimp [w]
      rw [hk,mul_one]
      have := energy_pos hm k
      positivity
    rw [hv] at hp
    intro h
    rw [twoPoint_apply] at h
    rw [h,map_zero] at hp
    exact lt_irrefl _ hp


end
end FromAxioms.PeriodicVacuum
