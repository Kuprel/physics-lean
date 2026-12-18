import math.DispersiveOscillator

/-!
# All finite momentum cutoffs and the common low-frequency expansion
-/
namespace Theory.DispersiveWave
noncomputable section
open Real Set Filter Topology
open scoped ContDiff

/-- The unregulated value is r=0. For a finite cutoff L with s L² ≥ 1,
r is the reciprocal of s L². -/
def keep (s : ℝ) (r : Regulator) (p : ℝ) := 0 < p ∧ r.val*q s p ≤ 1

def cutoff {s L : ℝ} (h : 1 ≤ s * L^2) : Regulator :=
  ⟨(s*L^2)⁻¹,inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ h⟩

variable {s p L : ℝ} (r : Regulator)

theorem cutoff_iff (hs : 0 < s) (hL : 0 < L) (h : 1 ≤ s*L^2) :
    keep s (cutoff h) p ↔ 0 < p ∧ p ≤ L := by
  refine and_congr_right fun hp => ?_
  change (s*L^2)⁻¹ * (s*p^2) ≤ 1 ↔ _
  rw [inv_mul_le_iff₀ (by positivity),mul_one,mul_le_mul_iff_right₀ hs]
  exact sq_le_sq₀ hp.le hL.le

theorem continuum (s p : ℝ) : keep s unregulated p ↔ 0 < p := by
  simp [keep,unregulated]

theorem retain (s : ℝ) (hp : 0 < p) (h : q s p ≤ 1) : keep s r p :=
  ⟨hp,(mul_le_of_le_one_right r.property.1 h).trans r.property.2⟩

theorem energy_monotone (hs : 0 < s) {p p' : ℝ} (hp : 0 < p) (hl : p ≤ p') :
    frequency s r p ≤ frequency s r p' := by
  have hr := r.property.1
  unfold frequency q
  gcongr
  exact hp.le.trans hl

theorem exact_residual (hs : 0 < s) (hp : 0 < p) :
    frequency s r p ^ 2 / p^2 - 1 - q s p = r.val * q s p ^ 2 := by
  rw [frequency_sq r hs,factorization,mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]
  ring

theorem low_energy (hs : 0 < s) (hp : 0 < p) (hl : q s p ≤ 1/2) :
    keep s r p ∧
    |frequency s r p ^ 2 / p^2 - 1 - 1 * q s p| ≤ 1 * q s p ^ 2 := by
  refine ⟨retain r s hp (by linarith),?_⟩
  rw [one_mul,one_mul,exact_residual r hs hp,
    abs_of_nonneg (mul_nonneg r.property.1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) r.property.2

theorem linear_limit (s : ℝ) :
    Tendsto (fun p => frequency s r p / p) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun p => Real.sqrt (1 + q s p + r.val * q s p ^ 2)) := by
    unfold q
    fun_prop
  have h := hc.continuousAt (x:=0)
  simp only [ContinuousAt,q,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero,Real.sqrt_one] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (mul_div_cancel_left₀ _ (ne_of_gt (show 0 < p from hp))).symm

/-- The coefficient of q is recovered from the frequency itself. -/
theorem coefficient (hs : 0 < s) :
    Tendsto (fun p => (frequency s r p ^ 2 / p^2 - 1) / q s p) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun p => 1 + r.val * q s p) := by unfold q; fun_prop
  have t := h.continuousAt (x:=0)
  simp [ContinuousAt,q] at t
  refine (t.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have a : 0 < p := hp
  have b : q s p ≠ 0 := by unfold q; positivity
  rw [eq_add_of_sub_eq (exact_residual r hs a),eq_div_iff b]
  unfold q
  ring

theorem remove_cutoff {ι : Type*} {l : Filter ι} {L : ι → ℝ}
    (hs : 0 < s) (bound : ∀ i, 1 ≤ s*(L i)^2) (hl : Tendsto L l atTop) (p : ℝ) :
    Tendsto (fun i => frequency s (cutoff (bound i)) p) l
      (𝓝 (frequency s unregulated p)) := by
  have e := (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hl).const_mul_atTop hs).inv_tendsto_atTop
  exact (((e.mul_const (q s p ^ 2)).const_add (1 + q s p)).sqrt).const_mul p

/-- The error constant one is attained at the smallest allowed cutoff. -/
def minimal : Regulator := ⟨1,zero_le_one,le_rfl⟩

theorem sharp (hs : 0 < s) (hp : 0 < p) {B : ℝ}
    (h : ∀ r, |frequency s r p ^ 2 / p^2 - 1 - q s p| ≤ B * q s p ^ 2) : 1 ≤ B := by
  have e := h minimal
  rw [exact_residual minimal hs hp,abs_of_nonneg (mul_nonneg minimal.property.1 (sq_nonneg _))] at e
  exact le_of_mul_le_mul_right e (by unfold q; positivity)


end
end Theory.DispersiveWave
