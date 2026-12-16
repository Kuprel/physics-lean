import FromAxioms.BoseBox

/-!
# Infinite critical density in one and two dimensions

Apply Fatou to the nonnegative step functions associated with the
actual mode sums. The conclusion holds also for every simultaneous
limit of the box size and the nonpositive chemical potential.
-/
namespace FromAxioms.ModeLattice.Bose
open MeasureTheory Real Set Filter Topology
noncomputable section

theorem infrared {d : ℕ} [NeZero d] (hd : d ≤ 2) {T : ℝ} (ht : 0 < T)
    {a u : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hl : Tendsto a atTop (𝓝 0))
    (hb : ∀ n, 0 ≤ u n) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => gas d T (a n) (u n)) atTop atTop := by
  let F (n : ℕ) := step (a n) (excited (d:=d) T (u n))
  have E (n : ℕ) : ENNReal.ofReal (gas d T (a n) (u n)) =
      ∫⁻ x, ENNReal.ofReal (F n x) := by
    rw [box_integral (ha n) ht (hb n)]
    exact ofReal_integral_eq_lintegral_ofReal (step_int (ha n) ht (hb n))
      (Eventually.of_forall fun x => nonnegative ht (hb n) _)
  have L : (∫⁻ x : Space d, ENNReal.ofReal (occ T 0 ‖x‖)) = ⊤ := by
    by_contra h
    have P : 0 ≤ᵐ[volume] (fun x : Space d => occ T 0 ‖x‖) :=
      off_origin.mono fun x hx => positive ht le_rfl (norm_pos_iff.mpr hx)
    have M : Measurable (fun x : Space d => occ T 0 ‖x‖) := by unfold occ; fun_prop
    exact hd.not_gt ((dimension (d:=d) ht).mp
      ⟨M.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal P).mpr (lt_top_iff_ne_top.mpr h)⟩)
  have lim : ⊤ ≤ liminf (fun n => ENNReal.ofReal (gas d T (a n) (u n))) atTop := by
    simp_rw [E]
    refine le_trans ?_ (lintegral_liminf_le
      (fun n => (step_meas (a n) (excited (d:=d) T (u n))).ennreal_ofReal))
    rw [← L]
    apply lintegral_mono_ae
    filter_upwards [off_origin] with x hx
    exact (ENNReal.tendsto_ofReal (approach ht hu x hx _ (sample ha hl x))).liminf_eq.ge
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_lt_of_lt_liminf ((ENNReal.ofReal_lt_top (r:=r)).trans_le lim)]
    with n hn
  exact le_of_not_gt fun e => (not_le.mpr hn) (ENNReal.ofReal_le_ofReal e.le)
end
end FromAxioms.ModeLattice.Bose
