import math.BMNCutoffExistence

/-!
# Joint large-charge, large-bandwidth limits of actual levels
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Filter Topology Real
variable {ι : Type*} {F : Filter ι} {M : ι → ℕ} {z e : ι → ℝ} {g q : ℝ} {n : ℕ}

theorem finite_scale (hg : 0 < g) (r : Regime F M z) (n : ℕ)
    (hq : Tendsto (fun i => load (M i) (z i)) F (𝓝 q)) :
    Scaled F M z g n (fun _ => 1) (denom g q) (topValue g n q) where
  nonzero := Eventually.of_forall fun _ => one_ne_zero
  det _ he := by simpa only [div_one] using determinant_limit hg r he hq
  num _ he := by simpa only [div_one] using value_limit hg r he hq

/-- A spectral claim stated without postulating a level branch. -/
def Realized (F : Filter ι) (M : ι → ℕ) (z : ι → ℝ) (g : ℝ) (n : ℕ) (b : ℝ) :=
  ∃ e : ι → ℝ, LevelAt F M z g e ∧ Tendsto e F (𝓝 (bulkEnergy g n)) ∧
    Tendsto (fun i => response g n (e i) (z i)) F (𝓝 b)

theorem realizes_iff (hg : 0 < g) (r : Regime F M z) (n : ℕ) :
    Realized F M z g n (Modes.shift g n) ↔ Tendsto (fun i => load (M i) (z i)) F (𝓝 0) := by
  constructor
  · rintro ⟨e,h,he,hs⟩
    exact (threshold hg r he h).mp hs
  intro t
  have a := (finite_scale hg r n t).exists_level (by simp [denom]) hg r
  simpa only [Realized,topValue,denom,zero_mul,sub_zero,div_one] using a

theorem prediction (hg : 0 < g) (n : ℕ) (d : denom g q ≠ 0) :
    topValue g n q / denom g q =
      Modes.shift g n - q * Modes.divergence g n / denom g q := by
  have b : heavy g n ^ 2 = 2*Modes.tail g n^2 := by
    rw [heavy_eq hg.le,mul_pow,sq_sqrt (by norm_num)]
  rw [div_eq_iff d,topValue,← diagonal_shift hg.le,b]
  field_simp
  unfold denom slope Modes.divergence
  ring

theorem finite_prediction (hg : 0 < g) (r : Regime F M z) (n : ℕ)
    (hq : Tendsto (fun i => load (M i) (z i)) F (𝓝 q)) (d : denom g q ≠ 0) :
    Realized F M z g n (Modes.shift g n - q * Modes.divergence g n / denom g q) := by
  rw [← prediction hg n d]
  exact (finite_scale hg r n hq).exists_level d hg r

theorem fast_scale (hg : 0 < g) (r : Regime F M z) (n : ℕ)
    (hq : Tendsto (fun i => load (M i) (z i)) F atTop) :
    Scaled F M z g n (fun i => load (M i) (z i)) (-slope g) (-(light g n^2 * slope g)) where
  nonzero := (hq.eventually (eventually_gt_atTop 0)).mono fun _ h => ne_of_gt h
  det e he := by
    have v := ((offset_one hg r he).div_atTop hq).add (det_limit hg r he)
    rw [zero_add] at v
    apply v.congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    simp only [split_det,add_div,mul_div_cancel_left₀ _ hi.ne']
  num e he := by
    have v := ((initial_limit hg r he).div_atTop hq).add (change_limit hg r he)
    rw [zero_add] at v
    apply v.congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    simp only [split_value,add_div,mul_div_cancel_left₀ _ hi.ne']

theorem fast_prediction (hg : 0 < g) (r : Regime F M z) (n : ℕ)
    (hq : Tendsto (fun i => load (M i) (z i)) F atTop) :
    Realized F M z g n (light g n^2) ∧
    ∀ e : ι → ℝ, LevelAt F M z g e → Tendsto e F (𝓝 (bulkEnergy g n)) →
      Tendsto (fun i => response g n (e i) (z i)) F (𝓝 (light g n^2)) := by
  have a := fast_scale hg r n hq
  have d : -slope g ≠ 0 := neg_ne_zero.mpr (by unfold slope; positivity)
  have h : -(light g n^2*slope g)/ -slope g = light g n^2 := by
    rw [div_eq_iff d,mul_neg]
  have b := a.exists_level d hg r
  rw [h] at b
  exact ⟨b,fun _ u v => h ▸ a.rate d hg r v u⟩

end
end Theory.PlaneWave.Cutoff
