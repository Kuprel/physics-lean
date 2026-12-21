import CheckLinearCrossing

/-!
# The first nonpositive spatial response

Test every physical point in a spatial ball, rounding in each finite
box. The threshold for the squared search radius divided by time is
(5 - √10) divided by the energy rate. The linear sign theorem guarantees
a nonempty search in all sufficiently late boxes.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {D d : ℝ} {x : ℕ × ℕ × ℕ}

theorem positive_inside (h : M.energyRate*D < lowerRoot) :
    ∀ᶠ x in lateBoxes, ¬M.Crosses D x := by
  have a : M.energyRate * max D 0 < lowerRoot := by
    rw [mul_max_of_nonneg _ _ M.energyRate_nonneg,mul_zero]
    exact max_lt h root_pos
  have k : Continuous (fun s => shape (M.energyRate*s)) := by unfold shape; fun_prop
  obtain ⟨d,u,b⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_max_right D 0)) k.continuousOn
  have p : 0 < shape (M.energyRate*d) := by
    by_contra! z
    exact a.not_ge (((shape_sign _).mp z).1.trans
      (mul_le_mul_of_nonneg_left u.2 M.energyRate_nonneg))
  filter_upwards [M.profile_uniform D p,M.signal_pos] with x e v
  rintro ⟨z,w,q,r⟩
  have f := b (show ‖z‖^2/stamp x.1 ∈ Icc 0 (max D 0) from
    ⟨div_nonneg (sq_nonneg _) (stamp_pos _).le,q.trans (le_max_left _ _)⟩)
  have y := (abs_lt.mp (e z w q)).1
  change shape _ ≤ shape _ at f
  linarith only [y,f,div_nonpos_of_nonpos_of_nonneg r v.le]

theorem crossing_bounds (h : lowerRoot < M.energyRate*D) :
    ∃ d : ℝ, 0 < d ∧ d < D ∧ ∀ᶠ x in lateBoxes, M.Crosses d x := by
  have p := pos_of_mul_pos_right (root_pos.trans h) M.energyRate_nonneg
  have q := pos_of_mul_pos_left (root_pos.trans h) p.le
  have j : lowerRoot/M.energyRate < min D (upperRoot/M.energyRate) :=
    lt_min ((div_lt_iff₀ q).mpr (by rwa [mul_comm])) (div_lt_div_of_pos_right root_lt q)
  obtain ⟨d,u,w⟩ := exists_between j
  obtain ⟨b,c⟩ := lt_min_iff.mp w
  have v := (div_pos root_pos q).trans u
  obtain ⟨i,a⟩ := Finset.card_pos.mp (by rw [card_side]; decide : 0 < (side timeAxis).card)
  have r : lowerRoot < M.energyRate*d := by rw [mul_comm]; exact (div_lt_iff₀ q).mp u
  have l : M.energyRate*d < upperRoot := by rw [mul_comm]; exact (lt_div_iff₀ q).mp c
  refine ⟨d,v,b,?_⟩
  filter_upwards [M.negative_between a (scaledDistance_limit v.le) r l] with x k
  rw [lateral,dif_pos a] at k
  refine ⟨_,_,?_,k.le⟩
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,sq_abs,scaledDistance,
    Real.sq_sqrt (mul_nonneg v.le (stamp_pos _).le),
    mul_div_cancel_right₀ _ (stamp_pos _).ne']

theorem rate_of_crossing (h : ∃ᶠ x in lateBoxes, M.Crosses D x) :
    lowerRoot ≤ M.energyRate*D := by
  by_contra! b
  exact h (M.positive_inside b)

theorem gap_of_crossing (h : ∃ᶠ x in lateBoxes, M.Crosses D x) :
    let Δ := lowerRoot/D/8000000
    0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have a := M.rate_of_crossing h
  have p := pos_of_mul_pos_right (root_pos.trans_le a) M.energyRate_nonneg
  have q := div_pos root_pos p
  exact ⟨div_pos q (by norm_num),M.data.energy_gap q ((M.fast_iff q).mpr ((div_le_iff₀ p).mpr a))⟩

theorem crossing_iff :
    (∃ D : ℝ, ∃ᶠ x in lateBoxes, M.Crosses D x) ↔ 0 < M.energyRate := by
  constructor
  · rintro ⟨D,h⟩
    have k := root_pos.trans_le (M.rate_of_crossing h)
    exact pos_of_mul_pos_left k (pos_of_mul_pos_right k M.energyRate_nonneg).le
  intro p
  have h : lowerRoot < M.energyRate*(upperRoot/M.energyRate) := by
    rw [mul_div_cancel₀ _ p.ne']; exact root_lt
  obtain ⟨d,_,_,e⟩ := M.crossing_bounds h
  exact ⟨d,e.frequently⟩

/-- Infimum over the actual sign changes. A minimizer is unnecessary,
since rounding may make the contributing set half-open. -/
def firstCrossing (x : ℕ × ℕ × ℕ) :=
  sInf {d | M.Crosses d x}

theorem first_le (h : M.Crosses D x) : M.firstCrossing x ≤ D := by
  refine csInf_le ⟨0,?_⟩ h
  rintro _ ⟨z,_,u,_⟩
  exact (div_nonneg (sq_nonneg _) (stamp_pos _).le).trans u

theorem first_linear_bound :
    ∀ᶠ x in lateBoxes, M.firstCrossing x ≤ 1024 * stamp x.1 :=
  M.crossing_linear.mono fun _ b => M.first_le b

theorem first_ge (h : M.energyRate*D < lowerRoot) :
    ∀ᶠ x in lateBoxes, D ≤ M.firstCrossing x := by
  filter_upwards [M.crossing_linear,M.positive_inside h] with x a b
  refine le_csInf ⟨_,a⟩ ?_
  rintro d ⟨z,f,q,r⟩
  by_contra! v
  exact b ⟨z,f,q.trans v.le,r⟩

theorem first_lt (h : lowerRoot < M.energyRate*D) :
    ∀ᶠ x in lateBoxes, M.firstCrossing x < D := by
  obtain ⟨d,_,b,e⟩ := M.crossing_bounds h
  exact e.mono fun _ a => (M.first_le a).trans_lt b

theorem first_limit (p : 0 < M.energyRate) :
    Tendsto M.firstCrossing lateBoxes (𝓝 (lowerRoot/M.energyRate)) := by
  apply tendsto_order.mpr
  constructor
  · intro d h
    obtain ⟨u,a,b⟩ := exists_between h
    have k := (lt_div_iff₀ p).mp b
    rw [mul_comm] at k
    exact (M.first_ge k).mono fun _ e => a.trans_le e
  intro d h
  exact M.first_lt (by rw [mul_comm]; exact (div_lt_iff₀ p).mp h)

theorem first_diverges (h : M.energyRate = 0) :
    Tendsto M.firstCrossing lateBoxes atTop := by
  apply tendsto_atTop.mpr
  intro D
  exact M.first_ge (by rw [h,zero_mul]; exact root_pos)

theorem first_positive : ∀ᶠ x in lateBoxes, 0 < M.firstCrossing x := by
  rcases M.energyRate_nonneg.eq_or_lt with k|k
  · exact (M.first_diverges k.symm).eventually (eventually_gt_atTop 0)
  exact (M.first_limit k).eventually (lt_mem_nhds (div_pos root_pos k))

/-- The location alone recovers the rate, even when the rate vanishes. -/
theorem rate_from_first :
    Tendsto (fun x => lowerRoot / M.firstCrossing x) lateBoxes (𝓝 M.energyRate) := by
  rcases M.energyRate_nonneg.eq_or_lt with k|k
  · rw [← k]
    exact tendsto_const_nhds.div_atTop (M.first_diverges k.symm)
  have h := (tendsto_const_nhds (x:=lowerRoot)).div (M.first_limit k)
    (div_pos root_pos k).ne'
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ root_pos.ne'] at h
  exact h

theorem first_diverges_of_no_gap
    (h : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ)) :
    Tendsto M.firstCrossing lateBoxes atTop :=
  M.first_diverges (M.slow_iff.mp (M.slow_of_no_gap h))

/-- A fixed five-percent test, uniform over a whole spatial annulus. -/
def NegativeShell (D : ℝ) (x : ℕ × ℕ × ℕ) :=
  ∀ z, ∀ e : z timeAxis = 0, ‖z‖^2/stamp x.1 ∈ Icc (3*D) (4*D) →
    M.response x.2 x.1 (M.offset x.2 z e) < -(M.signal x / 20)

theorem shell_profile {z : ℝ} (u : z ∈ Icc (3:ℝ) 4) : shape z ≤ -(4/75) := by
  have p : 1 - 2*z/3 + z^2/15 ≤ -(2/5) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr u.1) (sub_nonneg.mpr u.2),u.1]
  have b : exp 2 < 15/2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_lt_d9,exp_pos 1]
  have q : 2/15 ≤ exp (-z/2) := by
    apply le_trans _ (exp_le_exp.mpr (show -(2:ℝ) ≤ -z/2 by linarith only [u.2]))
    rw [exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (exp_pos _)]
    linarith only [b]
  unfold shape
  linarith only [mul_le_mul_of_nonneg_right p (exp_pos (-z/2)).le,q]

theorem negative_shell (p : 0 < M.energyRate) :
    ∀ᶠ x in lateBoxes, M.NegativeShell (1/M.energyRate) x := by
  filter_upwards [M.profile_uniform (4*(1/M.energyRate)) (by norm_num : (0:ℝ) < 1/300),
    M.signal_pos] with x a b z e q
  have k : M.energyRate*(‖z‖^2/stamp x.1) ∈ Icc (3:ℝ) 4 := by
    have f := mul_le_mul_of_nonneg_left q.1 p.le
    have g := mul_le_mul_of_nonneg_left q.2 p.le
    rw [mul_left_comm,mul_div_cancel₀ _ p.ne',mul_one] at f
    rw [mul_left_comm M.energyRate 4,mul_div_cancel₀ _ p.ne',mul_one] at g
    exact ⟨f,g⟩
  have v := (abs_lt.mp (a z e q.2)).2
  have j : M.response x.2 x.1 (M.offset x.2 z e) / M.signal x < -(1/20) := by
    linarith only [v,shell_profile k]
  linarith only [(div_lt_iff₀ b).mp j]

theorem shell_iff :
    (∃ D : ℝ, 0 < D ∧ ∃ᶠ x in lateBoxes, M.NegativeShell D x) ↔ 0 < M.energyRate := by
  refine ⟨?_,fun a => ⟨_,one_div_pos.mpr a,(M.negative_shell a).frequently⟩⟩
  rintro ⟨d,p,h⟩
  obtain ⟨i,a⟩ := Finset.card_pos.mp (by rw [card_side]; decide : 0 < (side timeAxis).card)
  apply M.crossing_iff.mp
  refine ⟨4*d,(h.and_eventually M.signal_pos).mono ?_⟩
  rintro x ⟨w,v⟩
  let z := scaledDistance (3*d) x.1 • axis i
  have e : z timeAxis = 0 := by simp [z,axis,(side_iff.mp a).symm]
  have q : ‖z‖^2/stamp x.1 ∈ Icc (3*d) (4*d) := by
    unfold z
    rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,sq_abs,scaledDistance,
      Real.sq_sqrt (mul_nonneg (by positivity) (stamp_pos _).le),
      mul_div_cancel_right₀ _ (stamp_pos _).ne']
    exact ⟨le_rfl,by linarith only [p]⟩
  exact ⟨z,e,q.2,(w z e q).le.trans (neg_nonpos.mpr (by positivity))⟩

end MatchedModel

theorem matched_of_crossing
    (h : ∀ G, ∃ M : MatchedModel G, ∃ D : ℝ, ∃ᶠ x in MatchedModel.lateBoxes,
      M.Crosses D x) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,_,e⟩ := h G
  exact ⟨M,_,M.gap_of_crossing e⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.positive_inside
#print axioms WilsonPublicCheck.MatchedModel.crossing_bounds
#print axioms WilsonPublicCheck.MatchedModel.gap_of_crossing
#print axioms WilsonPublicCheck.MatchedModel.crossing_iff
#print axioms WilsonPublicCheck.MatchedModel.first_linear_bound
#print axioms WilsonPublicCheck.MatchedModel.first_limit
#print axioms WilsonPublicCheck.MatchedModel.rate_from_first
#print axioms WilsonPublicCheck.MatchedModel.first_diverges_of_no_gap
#print axioms WilsonPublicCheck.MatchedModel.negative_shell
#print axioms WilsonPublicCheck.MatchedModel.shell_iff
#print axioms WilsonPublicCheck.matched_of_crossing
