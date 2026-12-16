import FromAxioms.MassiveSpinorField
import FromAxioms.ShellSeparation

/-!
# Equal masses from the two independent vacuum orderings

Allow the particle and antiparticle spectra to have distinct mass
parameters. The two orderings can be evaluated separately, by switching
off the unused coefficient in each field. The spacelike vacuum locality
test alone forces both masses and both coupling magnitudes to agree.
-/
namespace FromAxioms.AntiparticleMass
noncomputable section
open SpinStatistics PremiseLinks MassiveModes SpectralBoost

variable {m n a b z : ℝ} {κ lam : ℂ}

def bracket (m n a b z : ℝ) (x : SpinFrame.Four) :=
  (a:ℂ) * MassiveScalar.D m x + ((z*b:ℝ):ℂ) * MassiveScalar.D n (-x)

theorem along_axis (h : Microcausal (bracket m n a b z)) (r : ℝ) (hr : 0 < r) :
    a * mass (spectrum m) r + z*b * mass (spectrum n) r = 0 := by
  have he : interval (axis r) = r^2 := by simp [axis,interval]
  have hx : 0 < interval (axis r) := by rw [he]; positivity
  have h' := h (axis r) hx
  have hd : MassiveScalar.normFactor ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [bracket,MassiveScalar.even,MassiveScalar.D,MassiveScalar.D,if_pos hx,if_pos hx,
    he,Real.sqrt_sq hr.le,MassiveScalar.radial,MassiveScalar.radial,← mul_div_assoc,
    ← mul_div_assoc,← add_div,div_eq_zero_iff] at h'
  exact_mod_cast h'.resolve_right hd

theorem balance (hm : 0 ≤ m) (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < a ∨ 0 < b) (hz : z = 1 ∨ z = -1) :
    Microcausal (bracket m n a b z) ↔ m = n ∧ z = -1 ∧ a = b := by
  constructor
  · intro h
    have e := along_axis h 1 one_pos
    have hp := positive m one_pos
    have hq := positive n one_pos
    rcases hz with rfl|rfl
    · rw [one_mul] at e
      rcases hw with ha'|hb'
      · linarith [mul_pos ha' hp,mul_nonneg hb hq.le]
      · linarith [mul_pos hb' hq,mul_nonneg ha hp.le]
    · rw [neg_one_mul,neg_mul,← sub_eq_add_neg,sub_eq_zero] at e
      have hpq : 0 < a * mass (spectrum m) 1 := by
        rcases hw with ha'|hb'
        · exact mul_pos ha' hp
        · rw [e]; exact mul_pos hb' hq
      have ha' := pos_of_mul_pos_left hpq hp.le
      rw [e] at hpq
      have hb' := pos_of_mul_pos_left hpq hq.le
      have hu := ShellSeparation.unique hm hn ha' hb' (fun r hr => by
        have v := along_axis h r hr
        linarith)
      exact ⟨hu.1,rfl,hu.2⟩
  · rintro ⟨rfl,rfl,rfl⟩ x _
    simp [bracket,MassiveScalar.even]

theorem weight_pos (hw : κ ≠ 0 ∨ lam ≠ 0) : 0 < ‖κ‖^2 ∨ 0 < ‖lam‖^2 := by
  rcases hw with hk|hl
  · left; positivity
  · right; positivity

theorem scalar (hm : 0 ≤ m) (hn : 0 ≤ n) (hw : κ ≠ 0 ∨ lam ≠ 0) (hz : z = 1 ∨ z = -1) :
    Microcausal (fun x => MassiveScalar.C m κ 0 z x + MassiveScalar.C n 0 lam z x) ↔
      m = n ∧ z = -1 ∧ ‖κ‖ = ‖lam‖ := by
  have h : (fun x => MassiveScalar.C m κ 0 z x + MassiveScalar.C n 0 lam z x) =
      bracket m n (‖κ‖^2) (‖lam‖^2) z := by
    funext x
    by_cases hx : 0 < interval x
    · rw [MassiveScalar.C,MassiveScalar.C,if_pos hx,if_pos hx,
        (MassiveScalar.limit m κ 0 z hx).limUnder_eq,(MassiveScalar.limit n 0 lam z hx).limUnder_eq]
      simp [bracket]
    · simp [MassiveScalar.C,bracket,MassiveScalar.D,hx,interval_neg]
  rw [h,balance hm hn (sq_nonneg _) (sq_nonneg _) (weight_pos hw) hz,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem spinor (hm : 0 < m) (hn : 0 < n) (hw : κ ≠ 0 ∨ lam ≠ 0)
    (hz : z = 1 ∨ z = -1) (i : Fin 2) :
    Microcausal (fun x =>
      MassiveSpinorField.C hm κ 0 z i x + MassiveSpinorField.C hn 0 lam z i x) ↔
      m = n ∧ z = 1 ∧ ‖κ‖ = ‖lam‖ := by
  have h : (fun x => MassiveSpinorField.C hm κ 0 z i x + MassiveSpinorField.C hn 0 lam z i x) =
      bracket m n (m*‖κ‖^2) (n*‖lam‖^2) (-z) := by
    funext x
    by_cases hx : 0 < interval x
    · rw [MassiveSpinorField.C,MassiveSpinorField.C,if_pos hx,if_pos hx,
        (MassiveSpinorField.limit hm κ 0 z i hx).limUnder_eq,
        (MassiveSpinorField.limit hn 0 lam z i hx).limUnder_eq]
      simp [bracket,MassiveSpinorField.D]
      ring
    · simp [MassiveSpinorField.C,bracket,MassiveScalar.D,hx,interval_neg]
  have hw' := (weight_pos hw).imp (mul_pos hm) (mul_pos hn)
  have hz' : -z = 1 ∨ -z = -1 := by rcases hz with rfl|rfl <;> simp
  rw [h,balance hm.le hn.le (by positivity) (by positivity) hw' hz',neg_inj]
  apply and_congr_right
  intro he
  rw [← he,mul_right_inj' hm.ne',sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

end
end FromAxioms.AntiparticleMass
