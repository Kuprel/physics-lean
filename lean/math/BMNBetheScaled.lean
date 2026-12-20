import math.BMNBetheRoots
import math.BMNBethePair

/-!
# Large-charge scaling of the finite scattering equations
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

theorem near_response (d : ℝ) {X W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx : Continuous X) (hw : Continuous W) (hc : 0 < cos (X p))
    (hs : sinc (X p) ≠ 0) (hp : 0 < W p) :
    ∀ᶠ q in 𝓝 p, ContinuousAt (fun a => response d (X a) (W a)) q := by
  filter_upwards [((continuous_cos.comp hx).tendsto p).eventually (lt_mem_nhds hc),
    (continuous_sinc.comp hx).continuousAt.eventually_ne hs,(hw.tendsto p).eventually
      (lt_mem_nhds hp)] with q a b c
  exact response_limit d (hx.tendsto q) (hw.tendsto q) a b c

/-- z=1/J and u=Jx. These expressions remain regular at z=0. -/
def scaledWave (z u : ℝ) := u/π * sinc (z*u)
def scaledFreq (g z u : ℝ) := √(1+g*scaledWave z u^2)
def drift (g d z u : ℝ) :=
  u*((scaledFreq g z u-1)*response d (z*u) (scaledFreq g z u)-1)

variable {J n : ℕ} {g d u x : ℝ}

theorem wave_zero (n : ℕ) : scaledWave 0 (phaseSize n) = n := by
  rw [scaledWave,phaseSize,zero_mul,sinc_zero,mul_one,mul_div_cancel_right₀ _ pi_ne_zero]

theorem scaled_zero (g : ℝ) (n : ℕ) : scaledFreq g 0 (phaseSize n) = frequency g n := by
  rw [scaledFreq,wave_zero,frequency]

theorem scaled_continuous (g : ℝ) :
    Continuous (fun p : ℝ × ℝ => scaledFreq g p.1 p.2) := by
  unfold scaledFreq scaledWave
  fun_prop

theorem near_drift (hg : 0 ≤ g) (d : ℝ) (n : ℕ) : Near (drift g d) (phaseSize n) := by
  have x : Continuous (fun p : ℝ × ℝ => p.1*p.2) := by fun_prop
  have k := near_response d (p := (0,phaseSize n)) x (scaled_continuous g)
    (by simp) (by simp) (by simpa only [scaled_zero] using frequency_pos hg n)
  filter_upwards [k] with p h
  exact continuousAt_snd.mul ((((scaled_continuous g).continuousAt.sub
    continuousAt_const).mul h).sub continuousAt_const)

theorem wave_eq (hJ : 0 < J) (u : ℝ) :
    waveNumber J ((J:ℝ)⁻¹*u) = scaledWave (J:ℝ)⁻¹ u := by
  rw [waveNumber,← sinc_identity,scaledWave]
  field_simp

theorem scale_eq (hJ : 0 < J) (g u : ℝ) :
    freq J g ((J:ℝ)⁻¹*u) = scaledFreq g (J:ℝ)⁻¹ u := by
  rw [freq,band,wave_eq hJ,scaledFreq]

theorem small_branch (hJ : 0 < J) (hg : 0 ≤ g) (d : ℝ) (n : ℕ)
    (hx : (J:ℝ)⁻¹*u ∈ Ioo (-(π/2)) (π/2)) :
    Branch J n d ((J:ℝ)⁻¹*u) (freq J g ((J:ℝ)⁻¹*u)) ↔
      u-phaseSize n = (J:ℝ)⁻¹*drift g d (J:ℝ)⁻¹ u := by
  rw [branch_iff J n d hx (freq_pos J hg _),scale_eq hJ,phaseSize,drift]
  have k : (J:ℝ)*(J:ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  constructor
  · intro h; linear_combination h-u*k
  intro h; linear_combination h+u*k

theorem Solution.scaled (h : Solution J n g d x) (hJ : 0 < J) (hg : 0 ≤ g) :
    J*x-phaseSize n = (J:ℝ)⁻¹*drift g d (J:ℝ)⁻¹ (J*x) := by
  have a : (J:ℝ)⁻¹*((J:ℝ)*x) = x := inv_mul_cancel_left₀ (by positivity) _
  rw [← small_branch hJ hg d n (by rw [a]; exact h.in_range),a]
  exact h.branch

theorem inverse_limit : Tendsto (fun J : ℕ => (J:ℝ)⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop,?_⟩
  filter_upwards [eventually_gt_atTop 0] with J hJ
  change 0 < (J:ℝ)⁻¹
  positivity

theorem large_solutions (hg : 0 ≤ g) (d : ℝ) (hn : 0 < n) :
    ∃ x : ℕ → ℝ, (∀ᶠ J in atTop, Solution J n g d (x J)) ∧
      Tendsto (fun J : ℕ => J*x J) atTop (𝓝 (phaseSize n)) := by
  obtain ⟨y,hy,r⟩ := (near_drift hg d n).roots
  have u := hy.comp inverse_limit
  have hz : Tendsto (fun J : ℕ => (J:ℝ)⁻¹) atTop (𝓝 0) :=
    inverse_limit.mono_right nhdsWithin_le_nhds
  have z := hz.mul u
  rw [zero_mul] at z
  refine ⟨fun J => (J:ℝ)⁻¹*y (J:ℝ)⁻¹,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0,u.eventually (lt_mem_nhds
      (show 0 < phaseSize n by unfold phaseSize; positivity)),
      z.eventually (gt_mem_nhds (show 0 < π/2 by positivity)),inverse_limit.eventually r]
      with J hJ a b k
    have p : 0 < (J:ℝ)⁻¹*y (J:ℝ)⁻¹ := mul_pos (by positivity) a
    exact ⟨p,b,(small_branch hJ hg d n ⟨lt_trans (by linarith [pi_pos]) p,b⟩).mpr k⟩
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with J hJ
  simp only [Function.comp_def,mul_inv_cancel_left₀ (by positivity : (J:ℝ) ≠ 0)]

end
end Theory.PlaneWave.Bethe
