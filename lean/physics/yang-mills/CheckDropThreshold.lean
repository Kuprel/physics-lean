import CheckBendRateValues

/-!
# Sharp scale of the six axial measurements

A weighted drop somewhere below y² ≤ Dt forces mD ≥ 5 in the
cofinal limit. If mD > 5, one may take the outer endpoint at y² = Dt
for every sufficiently large n. The analogous first sign test uses a
smaller constant because it observes the response before integration.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {n : ℕ} {D : ℝ}

/-- This finite-time bound allows arbitrarily close radii and an
arbitrarily small strict change. -/
theorem drop_necessary (h : M.RadialDrop D n) :
    5 < D * (M.bendRate (stamp n) + 8/stamp n) := by
  obtain ⟨x,y,a,b,c,k⟩ := h
  rw [M.axialTriple_eq,M.axialTriple_eq] at k
  have p := stamp_pos n
  obtain ⟨z,v,u⟩ := M.radialData.core_of_drop p b k
  have q := a.trans v.1
  apply (M.radialData.core_necessary M.second_strict M.bendRate_anti p q u).trans_le
  have r : z^2 / stamp n ≤ D :=
    (div_le_iff₀ p).mpr ((pow_le_pow_left₀ q.le v.2.le 2).trans c)
  exact mul_le_mul_of_nonneg_right r (add_nonneg (M.bendRate_pos p).le (by positivity))

theorem drop_threshold (h : ∃ᶠ n in atTop, M.RadialDrop D n) : 5 ≤ D*M.energyRate := by
  have k := (M.bendRate_limit.add ((tendsto_const_nhds (x:=(8:ℝ))).div_atTop
    stamp_limit)).const_mul D
  rw [add_zero] at k
  exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds k
    (h.mono fun _ a => (M.drop_necessary a).le)

theorem sharp_gap_of_drop (h : ∃ᶠ n in atTop, M.RadialDrop D n) :
    let Δ := 5/D/8000000
    0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have l := M.drop_threshold h
  have p := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) l) M.energyRate_nonneg
  have q : 0 < 5/D := by positivity
  rw [mul_comm] at l
  exact ⟨by positivity,M.data.energy_gap q ((M.fast_iff q).mpr ((div_le_iff₀ p).mpr l))⟩

theorem bend_above_threshold (h : 5 < D*M.energyRate) :
    ∀ᶠ n in atTop, change (M.radialData.fluxCore (scaledDistance D n)) (stamp n) < 0 := by
  have p := pos_of_mul_pos_left (lt_trans (by norm_num) h) M.energyRate_nonneg
  let s := scaledDistance D
  have q (n : ℕ) : 0 < s n := sqrt_pos.mpr (mul_pos p (stamp_pos n))
  choose u a e using fun n => M.radialData.core_bend (q n) (stamp n)
  have f (n : ℕ) := (stamp_pos n).trans (a n).1
  have g : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n => (a n).1.le) stamp_limit
  have j : Tendsto (fun n => (u n-stamp n) / stamp n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop stamp_limit)
      (fun n => div_nonneg (sub_nonneg.mpr (a n).1.le) (stamp_pos n).le) ?_
    intro n
    exact div_le_div_of_nonneg_right (by linarith only [(a n).2]) (stamp_pos n).le
  have d : Tendsto (fun n => s n ^ 2/u n) atTop (𝓝 D) := by
    have z := (scaledDistance_limit p.le).div (j.add_const 1)
      (show (0:ℝ)+1 ≠ 0 by norm_num)
    rw [zero_add,div_one] at z
    refine z.congr fun n => ?_
    have b := stamp_pos n
    dsimp only [s,Pi.div_apply]
    rw [show (u n - stamp n) / stamp n + 1 = u n / stamp n by field_simp; ring,
      div_div_div_cancel_right₀ b.ne']
  let r := fun n => radius (s n) (u n)
  have l (n : ℕ) : u n ≤ r n := radius_ge _ (f n)
  have v : Tendsto r atTop atTop := tendsto_atTop_mono l g
  have z := (radius_limits (R:=r) g d
    (Eventually.of_forall fun n => ⟨f n,l n,(radius_sq _ _).trans (add_comm _ _)⟩)).2
  have w : Tendsto (fun n => s n^2 / r n^2) atTop (𝓝 0) := by
    simpa only [div_div, sq] using z.div_atTop v
  have k := (z.mul (w.const_sub 1)).mul_const M.energyRate
  rw [sub_zero,mul_one] at k
  filter_upwards [k.eventually (lt_mem_nhds h)] with n b
  have y := (f n).trans_le (l n)
  have c := angle_mem (s n) (f n)
  have m := M.bendRate_lower y
  rw [e n]
  apply M.radialData.bend_negative M.second_strict y c
  apply lt_of_lt_of_le b
  change s n^2/r n * (1-s n^2/r n^2) * M.energyRate ≤
    s n^2/r n^2 * (1-s n^2/r n^2) * (r n * M.bendRate (r n))
  rw [show s n^2/r n^2 * (1-s n^2/r n^2) * (r n * M.bendRate (r n)) =
    s n^2/r n * (1-s n^2/r n^2) * M.bendRate (r n) by field_simp]
  exact mul_le_mul_of_nonneg_left m (mul_nonneg (by positivity) (sub_nonneg.mpr c.2))

theorem drop_above_threshold (h : 5 < D*M.energyRate) :
    ∀ᶠ n in atTop, M.RadialDrop D n := by
  have p := pos_of_mul_pos_left (lt_trans (by norm_num) h) M.energyRate_nonneg
  filter_upwards [M.bend_above_threshold h] with n k
  have q := mul_pos p (stamp_pos n)
  exact M.drop_from_bend (sqrt_pos.mpr q) (sq_sqrt q.le).le k

theorem drop_iff :
    (∃ D : ℝ, ∃ᶠ n in atTop, M.RadialDrop D n) ↔ 0 < M.energyRate := by
  constructor
  · rintro ⟨D,h⟩
    have j : 0 < D*M.energyRate := lt_of_lt_of_le (by norm_num) (M.drop_threshold h)
    exact pos_of_mul_pos_right j (pos_of_mul_pos_left j M.energyRate_nonneg).le
  intro v
  exact ⟨6/M.energyRate,(M.drop_above_threshold
    (by rw [div_mul_cancel₀ _ v.ne']; norm_num)).frequently⟩

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.drop_necessary
#print axioms WilsonPublicCheck.MatchedModel.drop_threshold
#print axioms WilsonPublicCheck.MatchedModel.sharp_gap_of_drop
#print axioms WilsonPublicCheck.MatchedModel.drop_above_threshold
#print axioms WilsonPublicCheck.MatchedModel.drop_iff
