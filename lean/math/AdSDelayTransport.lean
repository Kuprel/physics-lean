import math.AdSDelayScale
import math.AdSDelayOrder

/-!
# Comparing the mass with a frozen level

Use the boundary speed times 1−M/factor(r) as comparison speed,
with M the mass at the starting sphere. This speed has a zero at the
radius corresponding to mass M. The comparison follows from the
dominant flux inequality even when the actual mass varies along
the curve.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

variable {s : Evolution} {T t x a b σ M v : ℝ} {r : ℝ → ℝ}

def divided (s : Evolution) (t x : ℝ) :=
  sin x * cos x * s.A (t,x) * energy s (t,x)

theorem density_split (s : Evolution) (t : ℝ) (p : x ∈ interiorRadius) :
    density s t x = factor x * divided s t x := by
  rw [density,← factor_simp p,divided]
  ring

def pathWeight (s : Evolution) (r : ℝ → ℝ) (t : ℝ) :=
  s.speed (t,π/2) * divided s t (r t)

theorem weight_cont (s : Evolution) (c : Continuous r) :
    Continuous (pathWeight s r) := by
  have j := continuous_id.prodMk c
  have y : Continuous (fun z => s.speed (z,π/2)) :=
    (smooth_speed s).continuous.comp (continuous_id.prodMk continuous_const)
  have v : Continuous (fun z => energy s z) :=
    (((smooth_dx (smooth_phi s)).continuous).pow 2).add ((smooth_velocity s).continuous.pow 2)
  exact y.mul ((((continuous_sin.comp c).mul (continuous_cos.comp c)).mul
    ((smooth_A s).continuous.comp j)).mul (v.comp j))

variable (h : s.solves T)
include h

theorem level_rate (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius)
    (l : σ = 1 ∨ σ = -1)
    (k : s.speed (t,π/2) * (factor x - M) ≤ σ * v * factor x) :
    0 ≤ σ * (current s t x + v*density s t x) +
      (-(s.speed (t,π/2) * divided s t x)) * (mass s t x - M) := by
  have y := abs_le.mp (dominant h u p)
  have z : -(s.speed (t,x)*density s t x) ≤ σ * current s t x := by
    rcases l with e|e
    · simpa only [e,one_mul] using y.1
    simpa only [e,neg_one_mul] using neg_le_neg y.2
  have g : 0 ≤ divided s t x := by
    have m := sn p
    have n := co p
    have r := pos h u (Ioo_subset_Icc_self p)
    unfold divided energy
    positivity
  have j := mul_le_mul_of_nonneg_right (delay_speed h u p) (density_nonneg h u p)
  rw [density_split s t p] at j z
  rw [density_split s t p,mass]
  linarith only [j,z,mul_le_mul_of_nonneg_right k g]

theorem level_transport {v : ℝ → ℝ} (a₀ : 0 ≤ a) (ab : a ≤ b) (b₀ : b ≤ T)
    (sign : σ = 1 ∨ σ = -1) (p : ∀ z ∈ Icc a b, r z ∈ interiorRadius)
    (d : ∀ z, HasDerivAt r (v z) z)
    (k : ∀ z ∈ Ioo a b, s.speed (z,π/2) * (factor (r z)-M) ≤ σ * v z * factor (r z)) :
    (σ = 1 → M ≤ mass s a (r a) → M ≤ mass s b (r b)) ∧
    (σ = -1 → M ≤ mass s b (r b) → M ≤ mass s a (r a)) := by
  have c : Continuous r := continuous_iff_continuousAt.mpr fun z => (d z).continuousAt
  have w : σ^2 = 1 := by rcases sign with y|y <;> rw [y] <;> norm_num
  have j := compare_ends (f := fun z => mass s z (r z) - M)
    (g := fun z => current s z (r z) + v z * density s z (r z)) w (weight_cont s c).neg
    ((path_cont s c.continuousOn p).sub continuousOn_const)
    (fun z e => (moving_mass h ⟨a₀.trans_lt e.1,e.2.trans_le b₀⟩ (p z (Ioo_subset_Icc_self e))
      (d z)).sub_const M)
    (fun z e => level_rate h (Icc_subset_Icc a₀ b₀ (Ioo_subset_Icc_self e))
      (p z (Ioo_subset_Icc_self e)) sign (k z e)) ab
  simpa only [sub_nonneg] using j

end
end Theory.AdSConcentration
