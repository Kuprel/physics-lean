import FromAxioms.BoseModes

/-!
# Infrared control in a finite box

Even in one and two dimensions, removing the ground state leaves a
summable series in each finite box at zero chemical potential. The
constant in the Gaussian majorant depends on the first allowed radius.
-/
namespace FromAxioms.ModeLattice.Bose
open MeasureTheory Real Set Filter Topology
noncomputable section
variable {d : ℕ} {T a b : ℝ}

def envelope (T a r : ℝ) := (1-exp (-(1/T)*a^2))⁻¹ * exp (-(1/T)*r^2)

theorem majorant (ha : 0 < a) (ht : 0 < T) (hb : 0 ≤ b) {r s : ℝ}
    (hs : a ≤ s) (hr : 0 ≤ r) (hrs : r ≤ s) :
    occ T b s ≤ envelope T a r := by
  have hE : 0 < 1-exp (-(1/T)*a^2) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by simp; positivity) (by positivity)))
  refine (upper ht hb (ha.trans_le hs)).trans ?_
  rw [occ,add_zero,envelope,inv_mul_eq_div,div_le_div_iff₀
    (by simpa using denom ht le_rfl (ha.trans_le hs)) hE, one_mul]
  have e : exp (-(1/T)*s^2) ≤ exp (-(1/T)*r^2) :=
    exp_monotone (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hr hrs 2) (by simp; positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by
    simpa using (denom ht le_rfl (ha.trans_le hs)).le))
  rw [mul_sub,← exp_add, neg_mul (1/T) (s^2),neg_add_cancel,exp_zero,mul_one,← neg_mul (1/T) (s^2)]
  exact sub_le_sub le_rfl (exp_monotone (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ ha.le hs 2) (neg_nonpos.mpr (show 0 ≤ 1/T by positivity))))

theorem envelope_int [NeZero d] (ht : 0 < T) (a : ℝ) :
    Integrable (fun x : Space d => envelope T a ‖x‖) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1:ℝ) < ((d-1:ℕ):ℝ) by linarith [(Nat.cast_nonneg (α:=ℝ) (d-1))])
    (by norm_num : (0:ℝ) < 2) (by positivity : 0 < 1/T)
  simp only [rpow_natCast,rpow_two] at hi
  unfold envelope
  apply Integrable.const_mul
  rw [integrable_fun_norm_addHaar (volume : Measure (Space d)) (f:=fun x => exp (-(1/T)*x^2))]
  simpa only [Space,finrank_euclideanSpace_fin,smul_eq_mul] using hi

theorem nonnegative (ht : 0 < T) (hb : 0 ≤ b) (x : Space d) :
    0 ≤ excited T b x := by
  unfold excited
  split
  · exact le_rfl
  · exact positive ht hb (norm_pos_iff.mpr ‹_›)

theorem step_int [NeZero d] (ha : 0 < a) (ht : 0 < T) (hb : 0 ≤ b) :
    Integrable (step a (excited (d:=d) T b)) := by
  let c := (1+√(d:ℝ))⁻¹
  have hp : 0 < c := by unfold c; positivity
  have hi := (integrable_comp_smul_iff volume (fun x : Space d => envelope T a ‖x‖)
    hp.ne').mpr (envelope_int ht a)
  refine hi.mono' (step_meas _ _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [step,Real.norm_of_nonneg (nonnegative ht hb _),norm_smul,Real.norm_of_nonneg hp.le]
  by_cases he : mode a (index a x) = 0
  · rw [excited,if_pos he,envelope]
    have e : 0 < 1-exp (-(1/T)*a^2) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by simp; positivity) (by positivity)))
    positivity
  rw [excited,if_neg he]
  exact majorant ha ht hb (first ha _ he) (by positivity) (radius ha x he)

theorem box_integral [NeZero d] (ha : 0 < a) (ht : 0 < T) (hb : 0 ≤ b) :
    gas d T a b = ∫ x : Space d, step a (excited T b) x :=
  (sum_eq ha _ (step_int ha ht hb)).tsum_eq

theorem ceiling [NeZero d] (ha : 0 < a) (ht : 0 < T) (hb : 0 ≤ b) :
    gas d T a b ≤ gas d T a 0 := by
  rw [box_integral ha ht hb,box_integral ha ht le_rfl]
  apply integral_mono (step_int ha ht hb) (step_int ha ht le_rfl)
  intro x
  simp only [step,excited]
  split
  · exact le_rfl
  · exact upper ht hb (norm_pos_iff.mpr ‹_›)
end
end FromAxioms.ModeLattice.Bose
