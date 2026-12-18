import math.CoulombCancellation
import math.CoulombWork

/-!
# Simultaneous failure of energy and force for signed shrinking clouds

Arrange exact cancellation of the interaction energy. The radial
component of the force is then strictly negative because the field
of a point charge decreases faster than its potential. Strictness
persists for sufficiently narrow smooth bumps at each separation.
-/
namespace Theory.CoulombProfiles.Cancellation
open MeasureTheory Filter Topology Real Metric QEDCoulomb ConcentratingPairs
open scoped ContDiff InnerProductSpace
noncomputable section

def load (x : Space) (n : ℕ) (w : Two) :=
  weight (ρ x n) (ρ 0 n) w • field 1 (w.1-w.2)

theorem finite {x : Space} (hx : x ≠ 0) :
    ∀ᶠ n in atTop, Integrable (load x n) (volume.prod volume) := by
  let C := ‖field 1 x‖ + 1
  have h : {z | ‖field 1 z‖ < C} ∈ 𝓝 (x-0) := by
    rw [sub_zero]
    exact (field_cont 1 hx).norm.preimage_mem_nhds (gt_mem_nhds (lt_add_one _))
  filter_upwards [(cluster x).near (cluster 0) h] with n hn
  refine ((weight_int (cluster x) (cluster 0) n).norm.mul_const C).mono' ?_ ?_
  · have a : Measurable (weight (ρ x n) (ρ 0 n)) :=
      (((cluster x).measurable n).comp measurable_fst).mul
        (((cluster 0).measurable n).comp measurable_snd)
    have b : Measurable (field 1) := by unfold field; fun_prop
    exact (a.smul (b.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  · filter_upwards with w
    simp only [load,norm_smul]
    by_cases h' : weight (ρ x n) (ρ 0 n) w = 0
    · simp [h']
    exact mul_le_mul_of_nonneg_left (le_of_lt (hn w h')) (norm_nonneg _)

theorem blend_force {x y : Space} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ n in atTop, ∀ t : ℝ, force 1 (blend y x n t) (ρ 0 n) =
      t • force 1 (ρ y n) (ρ 0 n) + (1-t) • force 1 (ρ x n) (ρ 0 n) := by
  filter_upwards [finite hx,finite hy] with n h k t
  have e (w : Two) : weight (blend y x n t) (ρ 0 n) w • field 1 (w.1-w.2) =
      t • load y n w + (1-t) • load x n w := by
    simp only [load,weight,blend,add_mul,mul_assoc,add_smul,smul_smul]
  unfold force pair
  simp_rw [e]
  have h₁ : Integrable (fun w => t • load y n w) (volume.prod volume) := k.smul t
  have h₂ : Integrable (fun w => (1-t) • load x n w) (volume.prod volume) := h.smul (1-t)
  rw [integral_add h₁ h₂,integral_smul,integral_smul]
  rfl

def radial (x y : Space) (n : ℕ) : ℝ := ⟪x,force 1 (ρ y n) (ρ 0 n)⟫_ℝ

theorem radial_limit (x : Space) {y : Space} (hy : y ≠ 0) :
    Tendsto (radial x y) atTop (𝓝 ⟪x,field 1 y⟫_ℝ) := by
  have h := (convergence (cluster y) (cluster 0) (controlled y) (controlled 0)
    (regular y) (regular 0) hy 1).2
  rw [sub_zero,← force_eq _ _ _ hy,one_mul,one_smul] at h
  exact tendsto_const_nhds.inner h

theorem strict {x : Space} (hx : ‖x‖ = 1) {a : ℝ} (ha : 1 < a) :
    potential 1 1 1 x * ⟪x,field 1 (a • x)⟫_ℝ <
    potential 1 1 1 (a • x) * ⟪x,field 1 x⟫_ℝ := by
  have hp : 0 < a := by linarith
  simp only [potential,field,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_of_nonneg hp.le,hx,one_pow,inv_one,mul_one]
  field_simp
  linarith

theorem reverse {x : Space} (hx : ‖x‖ = 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ f g, Localized x δ f ∧ Localized 0 δ g ∧ interaction 1 f g = 0 ∧
      ⟪x,force 1 f g⟫_ℝ < 0 := by
  let y := (1+δ/2) • x
  have hxy : dist y x = δ/2 := by
    rw [dist_eq_norm, show y-x = (δ/2) • x by unfold y; rw [add_smul,one_smul]; abel,
      norm_smul,Real.norm_of_nonneg (by positivity),hx,mul_one]
  have hy : ‖y‖ = 1+δ/2 := by
    unfold y; rw [norm_smul,Real.norm_of_nonneg (by positivity),hx,mul_one]
  have h₁ : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have h₂ : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; positivity)
  have h : potential 1 1 1 y < potential 1 1 1 x := by
    simp only [potential,hx,hy,inv_one,mul_one]
    exact mul_lt_of_lt_one_right (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  have a := ((point h₁).mul (radial_limit x h₂)).eventually_lt
    ((point h₂).mul (radial_limit x h₁)) (strict hx (by linarith : 1 < 1+δ/2))
  have all : ∀ᶠ n in atTop, ∃ f, Localized x δ f ∧ Localized 0 δ (ρ 0 n) ∧
      interaction 1 f (ρ 0 n) = 0 ∧ ⟪x,force 1 f (ρ 0 n)⟫_ℝ < 0 := by
    filter_upwards [(point h₂).eventually_lt (point h₁) h,a,blend_force h₁ h₂,
      (cluster 0).shrink δ hd,(cluster x).shrink δ hd,(cluster y).shrink (δ/2) (by positivity)]
      with n hn hr hf hg hx' hy'
    let t := cross x n / (cross x n - cross y n)
    have hn' := sub_pos.mpr hn
    refine ⟨blend y x n t,⟨(blend_regular _ _ _ _).1,(blend_regular _ _ _ _).2,
      blend_mass _ _ _ _,?_⟩,⟨regular _ _,(bump 0 n).contDiff_normed,(cluster 0).mass n,hg⟩,
      ?_,?_⟩
    · intro z hz
      by_cases hzx : ρ x n z = 0
      · have hzy : ρ y n z ≠ 0 := fun he => hz (by simp [blend,hzx,he])
        linarith [dist_triangle z y x,hy' z hzy]
      exact hx' z hzx
    · rw [blend_energy]
      unfold t
      field_simp
      ring
    · rw [hf,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      change t * radial x y n + (1-t) * radial x x n < 0
      unfold t
      field_simp
      linarith
  obtain ⟨n,f,hf⟩ := all.exists
  exact ⟨f,ρ 0 n,hf⟩

private theorem concentrated {x : Space} {w : ℕ → Cloud}
    (h : ∀ n, Localized x (radius n/4) (w n)) : Cluster volume w x 1 := by
  refine ⟨fun n => (h n).1.cont.measurable,
    fun n => (h n).1.cont.integrable_of_hasCompactSupport (h n).1.compact,
    fun n => (h n).2.2.1,?_⟩
  intro δ hd
  filter_upwards [small.eventually (gt_mem_nhds hd)] with n hn z hz
  linarith [(h n).2.2.2 z hz]

theorem joint_counterexample {x : Space} (hx : ‖x‖ = 1) :
    ∃ u v : ℕ → Cloud, Cluster volume u x 1 ∧ Cluster volume v 0 1 ∧
      (∀ n, ContDiff ℝ ∞ (u n) ∧ ContDiff ℝ ∞ (v n) ∧
        Disjoint (Function.support (u n)) (Function.support (v n)) ∧
        interaction 1 (u n) (v n) = 0 ∧ ⟪x,force 1 (u n) (v n)⟫_ℝ < 0) ∧
      ¬Tendsto (fun n => interaction 1 (u n) (v n)) atTop (𝓝 (potential 1 1 1 x)) ∧
      ¬Tendsto (fun n => -gradient (displaced 1 (u n) (v n)) 0) atTop
        (𝓝 (-gradient (potential 1 1 1) x)) := by
  choose u v h using fun n => reverse hx (show 0 < radius n/4 by have := pos n; positivity)
  have hu := concentrated fun n => (h n).1
  have hv := concentrated fun n => (h n).2.1
  refine ⟨u,v,hu,hv,?_,?_,?_⟩
  · intro n
    refine ⟨(h n).1.2.1,(h n).2.1.2.1,?_,(h n).2.2⟩
    apply Set.disjoint_left.mpr
    intro z hz ht
    have a := (h n).1.2.2.2 z hz
    have b := (h n).2.1.2.2.2 z ht
    have e := dist_triangle x z 0
    rw [dist_comm x z,dist_zero_right x,hx] at e
    have hy : radius n ≤ 1 := by unfold radius; rw [div_le_iff₀ (by positivity)]; simp
    linarith
  · intro ht
    have e := tendsto_nhds_unique ht
      (tendsto_const_nhds.congr fun n => (h n).2.2.1.symm)
    exact (show 0 < potential 1 1 1 x by rw [potential,hx]; positivity).ne' e
  · have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    intro ht
    rw [← force_eq _ _ _ hn,one_mul,one_smul] at ht
    have hp : 0 < ⟪x,field 1 x⟫_ℝ := by
      rw [field,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
      positivity
    have hd := work hu hv (fun n => (h n).1.1) (fun n => (h n).2.1.1) hn 1
    obtain ⟨n,hw,he⟩ := (hd.and ((tendsto_const_nhds.inner ht).eventually (lt_mem_nhds hp))).exists
    rw [hw.gradient,neg_neg] at he
    exact (not_lt.mpr he.le) (h n).2.2.2

end
end Theory.CoulombProfiles.Cancellation
