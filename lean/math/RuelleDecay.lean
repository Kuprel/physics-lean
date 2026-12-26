import Mathlib
import math.Irreducible

/-!
# Estimates on a scattering ray

Time runs to positive infinity. Reversing the argument of each packet
implements the other ray. Polynomial factors preserve rapid decay.
-/
namespace Theory.Ruelle
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def Tame (f : ℝ → E) := ∃ n : ℕ, ∀ᶠ t in atTop, ‖f t‖ ≤ t ^ n

def Rapid (f : ℝ → E) := ∀ n : ℕ, ∀ᶠ t in atTop, ‖f t‖ ≤ (t ^ n)⁻¹

variable {f g : ℝ → E} {h : ℝ → F}

theorem Tame.const (x : E) : Tame (fun _ => x) :=
  ⟨1, by simpa using (eventually_ge_atTop ‖x‖)⟩

theorem Rapid.zero : Rapid (fun _ => (0 : E)) := by
  intro n
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa using (show 0 ≤ (t ^ n)⁻¹ by positivity)

theorem Rapid.congr (hf : Rapid f) (e : f =ᶠ[atTop] g) : Rapid g := by
  intro n
  filter_upwards [hf n, e] with t ht he
  rwa [← he]

theorem Rapid.tame (hf : Rapid f) : Tame f :=
  ⟨0, by simpa using hf 0⟩

theorem Tame.add (hf : Tame f) (hg : Tame g) : Tame (fun t => f t + g t) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n + 1, ?_⟩
  filter_upwards [hm, hn, eventually_ge_atTop (2 : ℝ)] with t h₁ h₂ ht
  have ho : 1 ≤ t := by linarith
  apply (norm_add_le _ _).trans
  rw [pow_succ]
  calc
    _ ≤ t ^ max m n + t ^ max m n := add_le_add
          (h₁.trans (pow_le_pow_right₀ ho (le_max_left ..)))
          (h₂.trans (pow_le_pow_right₀ ho (le_max_right ..)))
    _ ≤ _ := by rw [← mul_two]; gcongr

theorem Tame.neg (hf : Tame f) : Tame (fun t => - f t) := by simpa [Tame] using hf

theorem Tame.sub (hf : Tame f) (hg : Tame g) : Tame (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Rapid.add (hf : Rapid f) (hg : Rapid g) : Rapid (fun t => f t + g t) := by
  intro n
  filter_upwards [hf (n+1), hg (n+1), eventually_ge_atTop (2 : ℝ)] with t h₁ h₂ ht
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_two, pow_succ, mul_inv, mul_assoc]
  have hp : 0 < t := by linarith
  exact mul_le_of_le_one_right (by positivity) ((inv_mul_le_iff₀ hp).mpr (by simpa))

theorem Rapid.neg (hf : Rapid f) : Rapid (fun t => - f t) := by simpa [Rapid] using hf

theorem Rapid.sub (hf : Rapid f) (hg : Rapid g) : Rapid (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable {G : Type*} [NormedAddCommGroup G] {u : ℝ → G}

theorem Tame.product (hf : Tame f) (hh : Tame h) (hu : ∀ t, ‖u t‖ ≤ ‖f t‖ * ‖h t‖) :
    Tame u := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hh
  refine ⟨m+n, ?_⟩
  filter_upwards [hm, hn] with t h₁ h₂
  rw [pow_add]
  exact (hu t).trans (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

theorem Rapid.product (hf : Rapid f) (hh : Tame h) (hu : ∀ t, ‖u t‖ ≤ ‖f t‖ * ‖h t‖) :
    Rapid u := by
  obtain ⟨m, hm⟩ := hh
  intro n
  filter_upwards [hf (n+m), hm, eventually_gt_atTop (0 : ℝ)] with t h₁ h₂ ht
  refine (hu t).trans ((mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_)
  rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

theorem Tame.productRapid (hf : Tame f) (hh : Rapid h) (hu : ∀ t, ‖u t‖ ≤ ‖f t‖ * ‖h t‖) :
    Rapid u := hh.product hf (by intro t; rw [mul_comm]; exact hu t)

variable [NormedSpace ℂ E] [NormedSpace ℂ F] {A : ℝ → E →L[ℂ] F}

theorem Tame.act (ha : Tame A) (hf : Tame f) : Tame (fun t => A t (f t)) :=
  ha.product hf (fun t => (A t).le_opNorm _)

theorem Rapid.act (ha : Rapid A) (hf : Tame f) : Rapid (fun t => A t (f t)) :=
  ha.product hf (fun t => (A t).le_opNorm _)

theorem Tame.act_rapid (ha : Tame A) (hf : Rapid f) : Rapid (fun t => A t (f t)) :=
  ha.productRapid hf (fun t => (A t).le_opNorm _)

omit [NormedSpace ℂ E] in
theorem Rapid.vanish (hf : Rapid f) : Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ tendsto_inv_atTop_zero
  simpa using hf 1

theorem Rapid.cook [CompleteSpace E] {p : ℝ → E} (hf : Rapid f)
    (hc : Continuous f) (hd : ∀ t, HasDerivAt p (f t) t) :
    Tendsto p atTop (𝓝 (limUnder atTop p)) := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hf 2)
  apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := max 1 r) (fun t _ => hd t)
  have hi := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
    (show 0 < max 1 r by positivity)
  refine hi.mono' hc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
  intro t ht
  have h₁ := (le_max_left (1 : ℝ) r).trans (le_of_lt ht)
  rw [Real.rpow_neg (by linarith : 0 ≤ t), Real.rpow_two]
  exact hr t ((le_max_right _ _).trans (le_of_lt ht))

end
end Theory.Ruelle
