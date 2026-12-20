import math.BMNBetheSpectra
import math.BMNCutoffExcluded

/-!
# A sharp comparison with the eigenvalues of the projected string Hamiltonian
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Filter Topology Set Cutoff

variable {ι : Type*} {F : Filter ι} {M J : ι → ℕ} {g d : ℝ} {n : ℕ}

def Agreement (F : Filter ι) (M J : ι → ℕ) (g d : ℝ) (n : ℕ) :=
  ∃ e : ι → ℝ, (∀ᶠ i in F, Modes.Level (M i) g (1/(J i:ℝ)) (e i)) ∧
    Tendsto (fun i => J i*(level (J i) n g d - e i)) F (𝓝 0)

theorem agreement_iff (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) (hn : 0 < n)
    (hJ : Tendsto J F atTop) :
    Agreement F M J g d n ↔ Achieved F M J g n (correction g d n) := by
  have u := (level_rate hg hd hn).comp hJ
  constructor
  · rintro ⟨e,k,t⟩
    refine ⟨e,k,?_⟩
    have l := u.sub t
    rw [sub_zero] at l
    apply l.congr
    intro i
    rw [Function.comp_apply]
    ring
  rintro ⟨e,k,t⟩
  refine ⟨e,k,?_⟩
  have l := u.sub t
  rw [sub_self] at l
  apply l.congr
  intro i
  rw [Function.comp_apply]
  ring

theorem negative (hg : 0 < g) (hn : 0 < n) (hd : 0 ≤ d) : correction g d n < 0 := by
  have a : correction g d n ≤ correction g 0 n := by
    unfold correction
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (mismatch_pos hg hn).le)
  apply a.trans_lt
  rw [bare_formula hg.le]
  have p := frequency_pos hg.le n
  have h := at_least_one hg.le n
  have e : 0 < g*(n:ℝ)^2*(2*frequency g n-1) :=
    mul_pos (by positivity) (by linarith)
  field_simp
  linarith

/-- The string comparison fixes the phase strength within [0,1] and
the sharp cutoff regime independently, even for oscillating schedules. -/
theorem match_iff [F.NeBot] (hg : 0 < g) (hn : 0 < n) (hd : d ∈ Icc 0 1)
    (hM : Tendsto M F atTop) (hJ : Tendsto J F atTop) :
    Agreement F M J g d n ↔ d = 1 ∧
      Tendsto (fun i => ((M i:ℝ)+1)^2/(J i:ℝ)) F (𝓝 0) := by
  rw [agreement_iff hg.le hd hn hJ]
  by_cases h : d = 1
  · rw [(matches_iff hg hn d).mpr h,charge_threshold hg hM hJ]
    simp [h]
  have lo : Modes.shift g n < correction g d n := by
    rw [Modes.shift,correction]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (hd.2.lt_of_ne h)) (mismatch_pos hg hn))
  have hi := (negative hg hn hd.1).trans_le (sq_nonneg (light g n))
  rw [achieved_iff hJ]
  exact iff_of_false (excluded hg (charge_regime hM hJ) lo hi) (fun u => h u.1)

end
end Theory.PlaneWave.Bethe
