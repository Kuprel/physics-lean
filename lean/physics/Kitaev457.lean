import physics.KitaevVerify
import physics.KitaevSix
import physics.KitaevSeven

/-!
# Supersymmetry is broken through α = 457/1000 in the Kitaev ring

The analytic estimate covers [0, 439/1000]. Kernel-checked local inequalities
on six sites and seven sites cover [439/1000, 455/1000] and [455/1000, 457/1000].
The first zero is strictly greater than 457/1000. Its location within the
conjectured window and persistence through 1/2 remain open.
-/

set_option autoImplicit false

namespace Theory.Kitaev457
open Filter Set Kitaev KitaevBound KitaevLimit
open scoped Topology Real

theorem six {α : ℝ} (ha : α ∈ Icc (439/1000) (455/1000 : ℝ)) :
    0 < densityE α := by
  refine KitaevCheck.certificate (x := 439/1000) (y := 455/1000) (by decide)
    KitaevSix.witness_ok KitaevSix.lo_data KitaevSix.lo_gram
    KitaevSix.hi_data KitaevSix.hi_gram (by norm_num) (by norm_num) (by norm_num) ?_ ha
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

theorem seven {α : ℝ} (ha : α ∈ Icc (455/1000) (457/1000 : ℝ)) :
    0 < densityE α := by
  refine KitaevCheck.certificate (x := 455/1000) (y := 457/1000) (by decide)
    KitaevSeven.witness_ok KitaevSeven.lo_data KitaevSeven.lo_gram
    KitaevSeven.hi_data KitaevSeven.hi_gram (by norm_num) (by norm_num) (by norm_num) ?_ ha
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- The limiting ground energy per site is strictly positive on the closed
interval, including α = 457/1000. -/
theorem density_positive {α : ℝ} (ha : α ∈ Icc 0 (457/1000 : ℝ)) :
    0 < densityE α := by
  rcases le_total α (439/1000) with h | h
  · apply density_pos ⟨ha.1, by linarith [ha.2]⟩
    apply lt_of_le_of_lt h
    rw [lt_div_iff₀ (by positivity)]
    linarith [Real.pi_gt_d2]
  rcases le_total α (455/1000) with h' | h'
  · exact six ⟨h, h'⟩
  · exact seven ⟨h', ha.2⟩

/-- Existence and positivity for periodic rings of length n + 3. -/
theorem positive (α : ℝ) (ha : α ∈ Icc 0 (457/1000 : ℝ)) :
    ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
      Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 0 < e :=
  ⟨ringE α, densityE α, ring_ground α, ring_limit ⟨ha.1, by linarith [ha.2]⟩,
    density_positive ha⟩

/-- No phase-transition or monotonicity hypothesis is assumed. -/
theorem first_zero_gt_457 :
    ∃ a : ℝ, 457/1000 < a ∧ a ≤ 1/2 ∧ densityE a = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < a → 0 < densityE α := by
  obtain ⟨a, hlo, hhi, hz, hp⟩ := first_zero
  refine ⟨a, lt_of_not_ge fun h => ?_, hhi, hz, hp⟩
  exact (density_positive (α := a) ⟨le_trans (by positivity) hlo, h⟩).ne' hz

/-- The first zero of the limiting energy density on periodic rings.
The zero-density conclusion here applies at α = a. -/
theorem first_zero_ring :
    ∃ a : ℝ, 457/1000 < a ∧ a ≤ 1/2 ∧
      ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
        ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
          (α < a → 0 < e) ∧ (α = a → e = 0) := by
  obtain ⟨a, hlo, hhi, hz, hp⟩ := first_zero_gt_457
  refine ⟨a, hlo, hhi, fun α ha =>
    ⟨ringE α, densityE α, ring_ground α, ring_limit ha, hp α ha.1, ?_⟩⟩
  rintro rfl
  exact hz

/-- If the zero set is an upper interval as in the single-transition hypothesis, its endpoint
obeys the same strict lower bound. -/
theorem critical_window (a : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < a → 0 < e) ∧ (a ≤ α → e = 0)) :
    457/1000 < a ∧ a ≤ 1/2 := by
  refine ⟨lt_of_not_ge fun hle => ?_, critical_le_half a h⟩
  have hi : (457/1000 : ℝ) ∈ Icc 0 (1/2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨E, e, hE, he, _, hz⟩ := h _ hi
  have eq : E = ringE (457/1000) := funext fun n => ground_unique (hE n) (ring_ground _ _)
  subst E
  have hzero := (tendsto_nhds_unique (ring_limit hi) he).trans (hz hle)
  exact (density_positive (α := 457/1000) ⟨by norm_num, le_rfl⟩).ne' hzero

end Theory.Kitaev457
