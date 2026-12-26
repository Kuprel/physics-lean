import math.BMNFullRoot
import math.BMNFullLower

/-!
# Asymptotics of the two-loop ring away from a resonant free mode
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Real Comparison Filter Topology Finset

def Isolated (g : ℝ) (n : ℕ) :=
  ∀ m : ℕ, m ≠ n → leading g m ≠ leading g n

variable {g : ℝ} {n : ℕ} {e : ℕ → ℝ}

theorem isolated_of (hg : 0 < g) (hn : ∀ m : ℕ, m ≠ n → g*((m:ℝ)^2+n^2) ≠ 4) :
    Isolated g n := by
  intro m hm
  have k : (m:ℝ)^2 ≠ n^2 := by
    exact_mod_cast (show m^2 ≠ n^2 by
      rcases lt_or_gt_of_ne hm with h|h
      · exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne
      · exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne')
  apply sub_ne_zero.mp
  rw [leading,leading,show g*(m:ℝ)^2-g^2*m^4/4-(g*n^2-g^2*n^4/4) =
    g*((m:ℝ)^2-n^2)*(4-g*(m^2+n^2))/4 by ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hg.ne' (sub_ne_zero.mpr k))
    (sub_ne_zero.mpr (hn m hm).symm)) (by norm_num)

theorem coupling_limit (g : ℝ) (m : ℕ) :
    Tendsto (fun J => coupling J g m) atTop (𝓝 (g*(m:ℝ)^2)) := by
  have c : Tendsto (fun J => cos (angle J m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.tendsto _).comp (angle_zero m)
  simpa only [coupling,kinetic,mul_one] using ((first_limit m).const_mul g).mul c

theorem bare_limit (g : ℝ) (m : ℕ) :
    Tendsto (fun J => bare J g m) atTop (𝓝 (leading g m)) := by
  have a := (first_limit m).const_mul g
  have b := a.sub ((a.pow 2).div_const 4)
  rw [show g*(m:ℝ)^2-(g*m^2)^2/4 = leading g m by unfold leading; ring] at b
  exact b

def residue (J : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) (m : ℕ) :=
  channel J g n e m + 4*cos (angle J m)^2

theorem high_modes (hg : 0 < g) (n : ℕ) {a : ℝ} (he : Tendsto e atTop (𝓝 a)) :
    ∃ K : ℕ, ∀ᶠ J in atTop, ∀ m : ℕ, K ≤ m → 2*m ≤ J →
      bare J g m - e J ≠ 0 ∧
      |residue J g n (e J) m| ≤ (64*π^2/g)*(1/(m:ℝ)^2) := by
  have t : Tendsto (fun k : ℕ => (g/π^2)*(k:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((t.eventually
    (eventually_ge_atTop (16+|a|))).and (eventually_gt_atTop n))
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop 2,he.abs.eventually
    (gt_mem_nhds (show |a| < 16+|a| by linarith))] with J j b
  intro m hm mu
  obtain ⟨u,v⟩ := hK m hm
  have l := kinetic_lower j mu hg
  change 16+|a| ≤ g/π^2*(m:ℝ)^2 at u
  change |e J| < 16+|a| at b
  have p : 0 < m := by omega
  obtain ⟨c,d⟩ := high_bound (show 16 ≤ kinetic J g m by linarith [abs_nonneg a])
    (show |e J| ≤ kinetic J g m by linarith) (angle J m)
  refine ⟨c,?_⟩
  simp only [residue,channel,ite_eq_right (Ne.symm v.ne),coupling,bare]
  apply d.trans
  calc
    _ ≤ 64/(g/π^2*(m:ℝ)^2) := by gcongr
    _ = _ := by field_simp

end
end Theory.PlaneWave.FullTrace
