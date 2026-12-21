import checks.CheckGapSelected

/-!
# An exact three-reading version of the matched mass gap

The readings use just the selected energy density on the Euclidean time
axis. The disconnected constant cancels. No phase comparison is assumed.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay MassLaplace LaplaceTests Stress Real
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) {m : ℝ}

theorem three_iff :
    (∃ᶠ n in atTop, rawDrop (selectedPair M) (n+1) ≤ exp (-m)*rawDrop (selectedPair M) n) ↔
      m ≤ selectedRate M := by
  obtain ⟨μ,r⟩ := represent (varies M).law
  rw [← (show μ (Ioo 0 m) = 0 ↔ m ≤ selectedRate M from (varies M).edge r)]
  exact ⟨fun w => cools_window r w,fun d => (Eventually.of_forall (cools_all r d)).frequently⟩

theorem three_all (p : m ≤ selectedRate M) (n : ℕ) :
    rawDrop (selectedPair M) (n+1) ≤ exp (-m)*rawDrop (selectedPair M) n := by
  obtain ⟨μ,r⟩ := represent (varies M).law
  exact cools_all r ((varies M).edge r |>.mpr p) n

theorem three_bound (d : 0 < m)
    (b : ∃ᶠ n in atTop, rawDrop (selectedPair M) (n+1) ≤ exp (-m)*rawDrop (selectedPair M) n) :
    0 < m/2 ∧ Disjoint M.spectrum (Ioo 0 (m/2)) :=
  ⟨half_pos d,(Motion.gap_iff M).mpr (by linarith only [(three_iff M).mp b,(comparison M).2])⟩

theorem gap_criterion : MatchedGap ↔
    ∀ G, ∃ M : MatchedModel G, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∃ᶠ n in atTop, rawDrop (selectedPair M) (n+1) ≤ q*rawDrop (selectedPair M) n := by
  rw [Motion.gap_target]
  apply forall_congr'
  intro H
  apply exists_congr
  intro N
  constructor
  · intro p
    have j := (positive_iff N).mpr p
    exact ⟨exp (-selectedRate N),exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr j),
      (three_iff N).mpr le_rfl⟩
  rintro ⟨q,a,b,g⟩
  rw [← exp_log a] at g
  have j : 0 < -log q := neg_pos.mpr (log_neg a b)
  refine (positive_iff N).mp (j.trans_le ((three_iff N).mp ?_))
  rwa [neg_neg]

theorem countable_gap : MatchedGap ↔
    ∀ G, ∃ M : MatchedModel G, ∃ k : ℕ, 0 < k ∧
      ∃ᶠ n in atTop, (k:ℝ)*rawDrop (selectedPair M) (n+1) ≤
        ((k:ℝ)-1)*rawDrop (selectedPair M) n := by
  rw [gap_criterion]
  apply forall_congr'
  intro H
  apply exists_congr
  intro N
  constructor
  · rintro ⟨q,p,t,j⟩
    obtain ⟨k,e⟩ := exists_nat_gt (1/(1-q))
    have r := (div_lt_iff₀ (sub_pos.mpr t)).mp e
    have f : 0 < (k:ℝ) := (one_div_pos.mpr (sub_pos.mpr t)).trans e
    refine ⟨k,by exact_mod_cast f,j.mono fun n b => ?_⟩
    refine (mul_le_mul_of_nonneg_left b f.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [r]) (strict_drop N n).le
  rintro ⟨k,p,j⟩
  have v : 0 < (k:ℝ) := by exact_mod_cast p
  refine ⟨(k:ℝ)/(k+1),by positivity,(div_lt_one (by positivity)).mpr (lt_add_one _),
    j.mono fun n b => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have g : rawDrop (selectedPair N) (n+1) ≤ rawDrop (selectedPair N) n := by
    apply le_of_mul_le_mul_left _ v
    exact b.trans (mul_le_mul_of_nonneg_right (by linarith) (strict_drop N n).le)
  linarith only [b,g]

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.three_iff
#print axioms WilsonPublicCheck.Charge.three_all
#print axioms WilsonPublicCheck.Charge.three_bound
#print axioms WilsonPublicCheck.Charge.gap_criterion
#print axioms WilsonPublicCheck.Charge.countable_gap
