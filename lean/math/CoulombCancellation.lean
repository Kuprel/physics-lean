import math.CoulombProfiles

/-!
# Why fixed net charges by themselves do not suffice

Cancel the cross energy exactly with two oppositely weighted smooth
bumps. Their common support radius can be made arbitrarily small.
-/
namespace Theory.CoulombProfiles
open MeasureTheory Filter Topology Real Metric QEDCoulomb ConcentratingPairs
open scoped ContDiff
noncomputable section
namespace Cancellation

def radius (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
theorem pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
theorem small : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def bump (x : Space) (n : ℕ) : ContDiffBump x :=
  ⟨radius n/2, radius n, by have := pos n; positivity, by linarith [pos n]⟩

def ρ (x : Space) (n : ℕ) := (bump x n).normed volume

theorem regular (x : Space) (n : ℕ) : Regular (ρ x n) :=
  ⟨(bump x n).continuous_normed, (bump x n).hasCompactSupport_normed⟩

theorem cluster (x : Space) : Cluster volume (ρ x) x 1 := by
  refine ⟨fun n => (regular x n).cont.measurable, fun n => (bump x n).integrable_normed,
    fun n => (bump x n).integral_normed, ?_⟩
  intro δ hd
  filter_upwards [small.eventually (gt_mem_nhds hd)] with n hn y hy
  change y ∈ Function.support ((bump x n).normed volume) at hy
  rw [ContDiffBump.support_normed_eq,mem_ball] at hy
  exact hy.trans hn

theorem controlled (x : Space) : Controlled volume (ρ x) :=
  (cluster x).controlled (fun n => .inl ((bump x n).nonneg_normed))

def cross (x : Space) (n : ℕ) := pair volume (ρ x n) (ρ 0 n) (potential 1 1 1)

theorem point {x : Space} (hx : x ≠ 0) :
    Tendsto (cross x) atTop (𝓝 (potential 1 1 1 x)) := by
  have h := (convergence (cluster x) (cluster 0) (controlled x) (controlled 0)
    (regular x) (regular 0) hx 1).1
  rw [sub_zero] at h
  exact h.congr (fun n => subtraction (regular x n) (regular 0 n) 1)

def blend (x y : Space) (n : ℕ) (t : ℝ) : Cloud :=
  fun z => t * ρ x n z + (1-t) * ρ y n z

theorem blend_regular (x y : Space) (n : ℕ) (t : ℝ) :
    Regular (blend x y n t) ∧ ContDiff ℝ ∞ (blend x y n t) := by
  have h : ContDiff ℝ ∞ (blend x y n t) :=
    (contDiff_const.mul (bump x n).contDiff_normed).add
      (contDiff_const.mul (bump y n).contDiff_normed)
  refine ⟨⟨h.continuous, ?_⟩, h⟩
  exact ((regular x n).compact.mul_left (f := fun _ => t)).add
    ((regular y n).compact.mul_left (f := fun _ => 1-t))

theorem blend_mass (x y : Space) (n : ℕ) (t : ℝ) :
    (∫ z, blend x y n t z) = 1 := by
  unfold blend
  rw [integral_add (((cluster x).finite n).const_mul t)
    (((cluster y).finite n).const_mul (1-t)), integral_const_mul, integral_const_mul,
    (cluster x).mass, (cluster y).mass]
  ring

theorem blend_energy (x y : Space) (n : ℕ) (t : ℝ) :
    interaction 1 (blend x y n t) (ρ 0 n) = t * cross x n + (1-t) * cross y n := by
  rw [subtraction (blend_regular x y n t).1 (regular 0 n)]
  have h : kernel 1 (blend x y n t) (ρ 0 n) =
      fun w => t * kernel 1 (ρ x n) (ρ 0 n) w + (1-t) * kernel 1 (ρ y n) (ρ 0 n) w := by
    funext w
    simp only [kernel,weight,blend,smul_eq_mul]
    ring
  change (∫ w, kernel 1 (blend x y n t) (ρ 0 n) w ∂volume.prod volume) = _
  rw [h,integral_add ((integrable (regular x n) (regular 0 n) 1).const_mul t)
    ((integrable (regular y n) (regular 0 n) 1).const_mul (1-t)),
    integral_const_mul,integral_const_mul]
  rfl

def Localized (x : Space) (δ : ℝ) (f : Cloud) :=
  Regular f ∧ ContDiff ℝ ∞ f ∧ (∫ y, f y) = 1 ∧ ∀ y, f y ≠ 0 → dist y x < δ

theorem local_pair {x : Space} (hx : ‖x‖ = 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ f g, Localized x δ f ∧ Localized 0 δ g ∧ interaction 1 f g = 0 := by
  let y := (1+δ/2) • x
  have hxy : dist y x = δ/2 := by
    rw [dist_eq_norm, show y-x = (δ/2) • x by unfold y; rw [add_smul,one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity),hx,mul_one]
  have hy : ‖y‖ = 1+δ/2 := by
    unfold y; rw [norm_smul, Real.norm_of_nonneg (by positivity),hx,mul_one]
  have h₁ : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have h₂ : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; positivity)
  have h : potential 1 1 1 y < potential 1 1 1 x := by
    simp only [potential, hx, hy, inv_one, mul_one]
    exact mul_lt_of_lt_one_right (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  have he := ((point h₂).eventually_lt (point h₁) h).and
    (((cluster 0).shrink δ hd).and (((cluster x).shrink δ hd).and
      ((cluster y).shrink (δ/2) (by positivity))))
  obtain ⟨n,hn,hg,hx',hy'⟩ := he.exists
  let t := cross x n / (cross x n - cross y n)
  refine ⟨blend y x n t,ρ 0 n,⟨(blend_regular _ _ _ _).1,(blend_regular _ _ _ _).2,
    blend_mass _ _ _ _,?_⟩,⟨regular _ _,(bump 0 n).contDiff_normed,(cluster 0).mass n,hg⟩,?_⟩
  · intro z hz
    by_cases hzx : ρ x n z = 0
    · have hzy : ρ y n z ≠ 0 := fun he' => hz (by simp [blend,hzx,he'])
      linarith [dist_triangle z y x,hy' z hzy]
    exact hx' z hzx
  rw [blend_energy]
  have hn' := (sub_pos.mpr hn).ne'
  unfold t
  field_simp
  ring

theorem counterexample {x : Space} (hx : ‖x‖ = 1) :
    ∃ u v : ℕ → Cloud, Cluster volume u x 1 ∧ Cluster volume v 0 1 ∧
      (∀ n, ContDiff ℝ ∞ (u n) ∧ ContDiff ℝ ∞ (v n) ∧ interaction 1 (u n) (v n) = 0) ∧
      ¬Tendsto (fun n => interaction 1 (u n) (v n)) atTop (𝓝 (potential 1 1 1 (x-0))) := by
  choose u v h using fun n => local_pair hx (pos n)
  have cluster_of {a : Space} {w : ℕ → Cloud} (s : ∀ n, Localized a (radius n) (w n)) :
      Cluster volume w a 1 := by
    refine ⟨fun n => (s n).1.cont.measurable,
      fun n => (s n).1.cont.integrable_of_hasCompactSupport (s n).1.compact,
      fun n => (s n).2.2.1, ?_⟩
    intro δ hd
    filter_upwards [small.eventually (gt_mem_nhds hd)] with n hn z hz
    exact ((s n).2.2.2 z hz).trans hn
  refine ⟨u,v,cluster_of (fun n => (h n).1),cluster_of (fun n => (h n).2.1),
    fun n => ⟨(h n).1.2.1,(h n).2.1.2.1,(h n).2.2⟩,?_⟩
  intro ht
  have hz := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr (fun n => (h n).2.2.symm))
  have hp : 0 < potential 1 1 1 (x-0) := by rw [sub_zero, potential,hx]; positivity
  exact hp.ne' hz

end Cancellation
end
end Theory.CoulombProfiles
