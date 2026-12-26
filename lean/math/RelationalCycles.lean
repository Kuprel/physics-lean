import math.UntimedRadius

/-!
# Resolving the cycle count with two internal modes

At each event assume a second mode driven with a fixed dimensionless
relative rate √2. The pair determines elapsed time on the whole real line.
This extra assumption goes beyond the single timelike normal experiment.
-/

namespace Theory.EinsteinGeometry.NullPacket.Radius
noncomputable section
open JacobiEvolution.Relational
open scoped Real

/-- Both readings belong to the same event. The second dynamics is
rescaled by a fixed factor, independent of L. -/
def joint (L t : ℝ) := (snapshot L t, snapshot L (√2 * t))

variable {L t u : ℝ}

theorem joint_injective (l : L ≠ 0) : Function.Injective (joint L) := by
  intro t u e
  obtain ⟨n,hn⟩ := same_phase l (show snapshot L t = snapshot L u from congrArg Prod.fst e)
  obtain ⟨m,hm⟩ := same_phase l
    (show snapshot L (√2*t) = snapshot L (√2*u) from congrArg Prod.snd e)
  rw [← mul_sub,hn,← mul_assoc] at hm
  have p : 2*π*L ≠ 0 := mul_ne_zero (by positivity) l
  have eq := mul_right_cancel₀ p hm
  have z : (n : ℝ) = 0 := by
    by_contra nz
    exact irrational_sqrt_two.ne_rational m n ((eq_div_iff nz).mpr eq)
  exact sub_eq_zero.mp (hn.trans (by rw [z,zero_mul]))

private theorem twice (l : L ≠ 0) (b : (snapshot L t).B = 0) :
    snapshot L (2*t) = snapshot L 0 := by
  rw [snapshot_eq l,B_encode] at b
  have s := (mul_eq_zero.mp b).resolve_left l
  have c := Real.cos_sq_add_sin_sq (t/L)
  simp only [s,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at c
  rw [snapshot_eq l,snapshot_eq l,mul_div_assoc,Real.cos_two_mul',Real.sin_two_mul,s,c]
  simp

theorem both_zero (l : L ≠ 0) (a : (snapshot L t).B = 0)
    (b : (snapshot L (√2*t)).B = 0) : t = 0 := by
  have e : joint L (2*t) = joint L 0 := by
    rw [joint,joint,twice l a,mul_left_comm (√2) 2 t,twice l b,mul_zero]
  linarith [joint_injective l e]

def jointRadius (p : Record × Record) :=
  if p.1.B = 0 then radius p.2 else radius p.1

theorem joint_radius (l : 0 < L) (z : t ≠ 0) : jointRadius (joint L t) = L := by
  unfold jointRadius
  by_cases h : (joint L t).1.B = 0
  · rw [ite_eq_left h]
    exact read_radius (t := √2*t) l (fun b => z (both_zero l.ne' h b))
  · rw [ite_eq_right h]
    exact read_radius (t := t) l h

/-- A set-theoretic inverse on exact pairs of records. At launch all
radii give the same reading and the elapsed time is zero. -/
def jointTime (p : Record × Record) :=
  if p.1.B = 0 ∧ p.2.B = 0 then 0 else Function.invFun (joint (jointRadius p)) p

theorem joint_time (l : 0 < L) (t : ℝ) : jointTime (joint L t) = t := by
  by_cases z : t = 0
  · simp [jointTime,joint,z,snapshot_eq l.ne']
  have c : ¬ ((joint L t).1.B = 0 ∧ (joint L t).2.B = 0) :=
    fun h => z (both_zero l.ne' h.1 h.2)
  rw [jointTime,ite_eq_right c,joint_radius l z]
  exact Function.leftInverse_invFun (joint_injective l.ne') t

/-- A common unknown rate leaves a time-unit ambiguity, even for the pair. -/
theorem change_units (L r t c : ℝ) (h : c ≠ 0) :
    joint L (r/c * (c*t)) = joint L (r*t) := by
  rw [← mul_assoc,div_mul_cancel₀ _ h]

end
end Theory.EinsteinGeometry.NullPacket.Radius

namespace Theory.JacobiEvolution.Relational
open Set Filter Topology

/-- Finite lists of ideal probabilities can never separate all sufficiently
distant times with a positive uniform measurement tolerance. No dynamical
or continuity assumption is needed. -/
theorem close_returns {ι : Type*} [Fintype ι] (q : ℝ → ι → ℝ)
    (h : ∀ t i, q t i ∈ Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) (T : ℝ) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ T < t - s ∧ ∀ i, |q t i - q s i| < ε := by
  let u := fun k : ℕ => q k
  have b (n : ℕ) : u n ∈ Icc (0 : ι → ℝ) 1 := ⟨fun i => (h n i).1,fun i => (h n i).2⟩
  obtain ⟨a,_,φ,m,g⟩ := isCompact_Icc.tendsto_subseq b
  have c := Metric.tendsto_nhds.mp g (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := c.exists
  have grow : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp m.tendsto_atTop
  obtain ⟨j,hj,lt⟩ := (c.and (grow.eventually (eventually_gt_atTop (T + ↑(φ k))))).exists
  refine ⟨φ k,φ j,by positivity,by positivity,lt_sub_iff_add_lt.mpr lt,?_⟩
  intro i
  rw [← Real.dist_eq]
  apply lt_of_le_of_lt (dist_le_pi_dist (q (φ j)) (q (φ k)) i)
  apply lt_of_le_of_lt (dist_triangle_right _ _ a)
  change dist (q (φ k)) a < ε/2 at hk
  change dist (q (φ j)) a < ε/2 at hj
  linarith

/-- For any decoder there are an actual time and an admissible noisy
reading which cause an error larger than any proposed bound. -/
theorem no_uniform_error_bound {ι : Type*} [Fintype ι] (q : ℝ → ι → ℝ)
    (h : ∀ t i, q t i ∈ Icc (0:ℝ) 1) (decode : (ι → ℝ) → ℝ)
    {ε : ℝ} (he : 0 < ε) (T : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ p : ι → ℝ, (∀ i, |p i - q t i| < ε) ∧ T < |decode p - t| := by
  obtain ⟨s,t,hs,ht,gap,close⟩ := close_returns q h he (2*T)
  by_cases bad : T < |decode (q t) - t|
  · exact ⟨t,ht,q t,fun i => by simpa using he,bad⟩
  refine ⟨s,hs,q t,close,?_⟩
  linarith [(abs_le.mp (le_of_not_gt bad)).1,le_abs_self (decode (q t) - s)]

end Theory.JacobiEvolution.Relational
