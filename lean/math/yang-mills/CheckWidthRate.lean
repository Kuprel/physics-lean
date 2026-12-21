import CheckOffsets

/-!
# The exact spatial width of the Wilson increment at large times

The reflected increment has a decreasing negative logarithmic derivative.
Its values at adjacent times determine the limit of that derivative.
The transverse moment identities then identify the coefficient in the
spatial loss, including the case of zero exponential rate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Filter Topology Set Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonJet WilsonForms WilsonForms.Combo

namespace Width
variable {t : Index} {F : V → ℝ} {r : ℝ}

/-- Apply reflection positivity to a time derivative minus a multiple
of the original insertion. Both are placed at half the separation. -/
theorem clock_square (h : Regular t F) (w : PositiveTime t F)
    (p : 0 < r) (q : 0 < F (spine t r)) :
    D t F (spine t r) ^ 2 ≤ F (spine t r) * D t (D t F) (spine t r) := by
  let a := D t F (spine t r) / F (spine t r)
  have v := derived_pos h w (sub (atom (clock t,onRay t (r/2) (half_pos p))) a
    (atom ((((),none),none),onRay t (r/2) (half_pos p))))
  simp only [left,right,atom_pair,derived,kernel,joint,lifted,clock,
    Option.map_some,Option.map_none,op,mirror_axis,add_halves] at v
  change 0 ≤ D t (D t F) (spine t r) - a*D t F (spine t r) -
    a*(D t F (spine t r) - a*F (spine t r)) at v
  rw [show a*F (spine t r) = D t F (spine t r) from div_mul_cancel₀ _ q.ne',
    sub_self,mul_zero,sub_zero] at v
  unfold a at v
  field_simp at v
  linarith only [v]

theorem slope_falls (h : Regular t F) (w : PositiveTime t F)
    (q : ∀ r, 0 < r → 0 < F (spine t r)) :
    AntitoneOn (fun r => -D t F (spine t r) / F (spine t r)) (Ioi 0) := by
  apply WilsonRadial.decreasing (fun r p =>
    (spine_deriv (h.d t) p).neg.div (spine_deriv h p) (q r p).ne')
  intro r p
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  simp only [Pi.neg_apply]
  linarith only [clock_square h w p (q r p)]

end Width

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def incrementSlope (r : ℝ) := change M.radialData.X r / change M.radialData.Y r

theorem change_pos {r : ℝ} (p : 0 < r) : 0 < change M.radialData.Y r := by
  apply lt_of_lt_of_le _ (M.radialData.curvature_bounds p).1
  have q : 0 < r+2 := by positivity
  exact add_pos_of_pos_of_nonneg (M.lap_strict q)
    (mul_nonneg (by positivity) (M.radialData.down _ q))

theorem incrementSlope_anti : AntitoneOn M.incrementSlope (Ioi 0) := by
  let f := WilsonLaplace.increment timeAxis M.data.density
  have h : Regular timeAxis f :=
    regular_forward (regular_forward M.data.density_balance.regular)
  have e : (fun r => f (spine timeAxis r)) = change M.radialData.Y :=
    funext (increment_system M.data.density_balance M.data.density_positive
      M.data.density_anti M.density_limit (fun _ p => M.density_above p))
  have q (r : ℝ) (p : 0 < r) : 0 < f (spine timeAxis r) := by
    rw [congrFun e r]
    exact M.change_pos p
  have a := Width.slope_falls h (increment_pos M.data.density_positive) q
  have j (r : ℝ) (p : 0 < r) : -D timeAxis f (spine timeAxis r) /
      f (spine timeAxis r) = M.incrementSlope r := by
    have v := spine_deriv h p
    rw [e] at v
    rw [v.unique (change_deriv M.radialData.dy p),neg_neg,congrFun e r]
    rfl
  intro s u t v k
  rw [← j _ u,← j _ v]
  exact a u v k

def intervalSlope (n : ℕ) := -log (M.level (n+1) / M.level n) / 2

theorem intervalSlope_bounds (n : ℕ) :
    M.incrementSlope (stamp (n+1)) ≤ M.intervalSlope n ∧
      M.intervalSlope n ≤ M.incrementSlope (stamp n) := by
  have p := stamp_pos n
  have q := stamp_pos (n+1)
  have d (r : ℝ) (u : 0 < r) :
      HasDerivAt (fun s => log (change M.radialData.Y s)) (-M.incrementSlope r) r := by
    rw [incrementSlope,← neg_div]
    exact (change_deriv M.radialData.dy u).log (M.change_pos u).ne'
  have e : stamp n < stamp (n+1) := by rw [stamp_next]; linarith
  obtain ⟨r,h,j⟩ := exists_hasDerivAt_eq_slope _ (fun s => -M.incrementSlope s) e
    (fun x hx => (d x (p.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => d x (p.trans hx.1))
  have b := p.trans h.1
  rw [M.level_eq,M.level_eq,show stamp (n+1) - stamp n = 2 by rw [stamp_next]; ring] at j
  have v : M.intervalSlope n = M.incrementSlope r := by
    rw [intervalSlope,log_div (M.level_pos _).ne' (M.level_pos _).ne']
    linarith only [j]
  rw [v]
  exact ⟨M.incrementSlope_anti b q h.2.le,M.incrementSlope_anti p b h.1.le⟩

theorem intervalSlope_limit : Tendsto M.intervalSlope atTop (𝓝 M.energyRate) := by
  have h := (M.neighbor_limit.log (exp_pos _).ne').neg.div_const 2
  rw [log_exp,show -(-2*M.energyRate)/2 = M.energyRate by ring] at h
  exact h

theorem incrementSlope_limit :
    Tendsto (fun n => M.incrementSlope (stamp n)) atTop (𝓝 M.energyRate) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' M.intervalSlope_limit
    (M.intervalSlope_limit.comp (tendsto_sub_atTop_nat 1))
  · exact Eventually.of_forall fun n => (M.intervalSlope_bounds n).2
  filter_upwards [eventually_ge_atTop 1] with n h
  have u := (M.intervalSlope_bounds (n-1)).1
  rwa [Nat.sub_add_cancel h] at u

/-- The normalized transverse second moment. -/
def widthCoefficient (n : ℕ) :=
  stamp n * change M.radialData.spatialSecond (stamp n) / M.level n

theorem coefficient_bounds (n : ℕ) :
    7*M.incrementSlope (stamp n) ≤ M.widthCoefficient n ∧
      M.widthCoefficient n ≤ 7*M.incrementSlope (stamp n) + 16/(stamp n+1) := by
  let A := M.radialData
  let r := stamp n
  have p : 0 < r := stamp_pos n
  have q : 0 < r+2 := by positivity
  have u : 0 ≤ A.spatialSecond (r+2) := mul_nonneg (by positivity) (A.down _ q)
  have v : A.spatialSecond (r+2) ≤ change A.Y r :=
    (le_add_of_nonneg_left (A.subharmonic _ q)).trans (A.curvature_bounds p).1
  have w : 0 ≤ stepDown A.X (r+1) := sub_nonneg.mpr
    (A.x_falls (show 0 < r+1 by positivity) (show 0 < r+1+1 by positivity) (lt_add_one _).le)
  have k := (A.increment_bounds p).1
  have b : 0 ≤ 14/(r+1) := by positivity
  have d : 0 ≤ 2/(r+1) := by positivity
  have j : M.level n = change A.Y r := (M.level_eq n).symm
  have e := M.change_pos p
  unfold widthCoefficient incrementSlope
  rw [j,A.spatial_split p,← mul_div_assoc,div_le_div_iff_of_pos_right e,div_le_iff₀ e,
    add_mul,div_mul_cancel₀ _ e.ne']
  refine ⟨by linarith only [mul_nonneg b w,mul_nonneg d u],?_⟩
  have z : (16:ℝ)/(r+1) = 14/(r+1) + 2/(r+1) := by ring
  rw [z,add_mul,← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left k b))
    (mul_le_mul_of_nonneg_left v d)

theorem coefficient_limit :
    Tendsto M.widthCoefficient atTop (𝓝 (7*M.energyRate)) := by
  have d := M.incrementSlope_limit.const_mul 7
  have a := (tendsto_const_nhds (x:=(16:ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ 1 stamp_limit)
  have u := d.add a
  rw [add_zero] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le d u
    (fun n => (M.coefficient_bounds n).1) (fun n => (M.coefficient_bounds n).2)

theorem loss_le_coefficient (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    stamp n * M.spatialLoss n s ≤ M.widthCoefficient n * (s^2*M.level n) := by
  have k : M.spatialLoss n s ≤ s^2 * change M.radialData.spatialSecond (stamp n) :=
    (transverse_moments M.data.density_balance M.data.density_positive M.data.density_anti
      M.density_limit (fun _ p => M.density_above p) (stamp_pos n) hs).2.1
  apply (mul_le_mul_of_nonneg_left k (stamp_pos n).le).trans_eq
  have := M.level_pos n
  unfold widthCoefficient
  field_simp

def widthRatio (n : ℕ) (s : ℝ) := stamp n * M.spatialLoss n s / (s^2*M.level n)

theorem widthRatio_bounds (n : ℕ) {s : ℝ} (hs : 0 < s) :
    M.widthCoefficient (n+1) - 12*(s^2 / stamp (n+1))*(M.level n / M.level (n+1))
      ≤ M.widthRatio (n+1) s ∧ M.widthRatio (n+1) s ≤ M.widthCoefficient (n+1) := by
  let t := stamp (n+1)
  have p : 0 < t := stamp_pos _
  have a := M.level_pos (n+1)
  have r : 0 < s^2*M.level (n+1) := by positivity
  refine ⟨?_,(div_le_iff₀ r).mpr (M.loss_le_coefficient _ hs.le)⟩
  have e := (M.radialData.curvature_bounds (stamp_pos n)).1
  rw [← stamp_next,M.level_eq] at e
  have b : t^2 * change M.radialData.spatialFourth t ≤ 144 * M.level n :=
    (M.radialData.fourth_change p).trans (mul_le_mul_of_nonneg_left e (by norm_num))
  have d : s^2 * change M.radialData.spatialSecond t -
      s^4 * change M.radialData.spatialFourth t/12 ≤ M.spatialLoss (n+1) s :=
    (transverse_moments M.data.density_balance M.data.density_positive M.data.density_anti
      M.density_limit (fun _ q => M.density_above q) p hs.le).2.2
  rw [widthRatio,le_div_iff₀ r]
  apply le_trans _ (mul_le_mul_of_nonneg_left d p.le)
  unfold widthCoefficient
  change (t * _ / _ - 12*(s^2 / t)*_) * _ ≤ t * _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg s)]

/-- This holds for every positive sequence of displacements whose square
is little-o of the time separation. In particular it holds for a constant
nonzero physical displacement. -/
theorem widthRatio_limit {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n)
    (h : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 0)) :
    Tendsto (fun n => M.widthRatio n (s n)) atTop (𝓝 (7*M.energyRate)) := by
  have v := M.neighbor_limit.inv₀ (exp_pos _).ne'
  simp only [inv_div] at v
  have j := tendsto_add_atTop_nat 1
  have k := (M.coefficient_limit.comp j).sub (((h.comp j).const_mul 12).mul v)
  rw [mul_zero,zero_mul,sub_zero] at k
  have q : Tendsto (fun n => M.widthRatio (n+1) (s (n+1))) atTop (𝓝 (7*M.energyRate)) := by
    have b := (j.eventually hs).mono fun n u => M.widthRatio_bounds n u
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' k (M.coefficient_limit.comp j)
      (b.mono fun _ a => a.1) (b.mono fun _ a => a.2)
  apply (q.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with n u
  simp only [Function.comp_apply,Nat.sub_add_cancel u]

def boxWidth (s : ℕ → ℝ) (x : ℕ × ℕ × ℕ) :=
  stamp x.1 * M.lossReading x.2 x.1 (s x.1) / (s x.1 ^ 2 * M.signal x)

/-- First take cutoff, then period, then the distance. There is no
uniformity assumption about convergence in the first two limits. -/
theorem boxWidth_limit {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n)
    (h : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 0)) :
    Tendsto (M.boxWidth s) lateBoxes (𝓝 (7*M.energyRate)) := by
  have f (n : ℕ) (p : 0 < s n) :
      Tendsto (fun b => M.boxWidth s (n,b)) latticeLimit (𝓝 (M.widthRatio n (s n))) :=
    ((M.lossReading_limit n (s n)).const_mul (stamp n)).div ((M.reading_limit n).const_mul _)
      (mul_pos (sq_pos_of_pos p) (M.level_pos n)).ne'
  have t := M.widthRatio_limit hs h
  apply tendsto_order.mpr
  constructor
  · intro a b
    apply eventually_curry_iff.mpr
    filter_upwards [hs,t.eventually (lt_mem_nhds b)] with n p u
    exact (f n p).eventually (lt_mem_nhds u)
  intro a b
  apply eventually_curry_iff.mpr
  filter_upwards [hs,t.eventually (gt_mem_nhds b)] with n p u
  exact (f n p).eventually (gt_mem_nhds u)

theorem unit_width_limit :
    Tendsto (fun x => stamp x.1 * M.lossReading x.2 x.1 1 / M.signal x)
      lateBoxes (𝓝 (7*M.energyRate)) := by
  apply (M.boxWidth_limit (s:=fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop stamp_limit)).congr
  intro x
  simp only [boxWidth,one_pow,one_mul]

/-- A quantitative bound from the original six spatial comparisons. -/
theorem rate_of_spatial {c : ℝ}
    (h : ∃ᶠ n in atTop, ∃ᶠ b in latticeLimit,
      c * M.reading b n ≤ stamp n * M.lossReading b n 1) :
    c/7 ≤ M.energyRate := by
  have q : ∃ᶠ x in lateBoxes, c * M.signal x ≤ stamp x.1 * M.lossReading x.2 x.1 1 := by
    intro e
    exact h ((eventually_curry_iff.mp e).mono fun _ b => not_frequently.mpr b)
  have u := le_of_tendsto_of_tendsto_of_frequently (tendsto_const_nhds (x:=c))
    M.unit_width_limit ((q.and_eventually M.signal_pos).mono fun _ a =>
      (le_div_iff₀ a.2).mpr a.1)
  linarith only [u]

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Width.clock_square
#print axioms WilsonPublicCheck.MatchedModel.incrementSlope_limit
#print axioms WilsonPublicCheck.MatchedModel.coefficient_limit
#print axioms WilsonPublicCheck.MatchedModel.widthRatio_limit
#print axioms WilsonPublicCheck.MatchedModel.boxWidth_limit
#print axioms WilsonPublicCheck.MatchedModel.unit_width_limit
#print axioms WilsonPublicCheck.MatchedModel.rate_of_spatial
