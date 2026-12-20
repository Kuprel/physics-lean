import math.BMNBESRunning
import math.BMNBESWeakGain

/-!
# Kinematic factors in the crossover between weak and strong coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set
open Bethe (freq)

variable {n : ℕ} {g x y : ℕ → ℝ}

theorem running_bare (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n) :
    Tendsto (fun J : ℕ => J*Bethe.root J n (g J) 0) atTop (𝓝 (phaseSize n)) := by
  have t := a.mono_right nhdsWithin_le_nhds
  have b := (((t.mul_const ((n:ℝ)^2)).const_add 1).sqrt.const_mul 2).mul (angle_zero n)
  rw [mul_zero] at b
  have c := b.const_sub (phaseSize n)
  rw [sub_zero] at c
  have f : ∀ᶠ J : ℕ in atTop, 0 ≤ g J ∧
      Bethe.Solution J n (g J) 0 (Bethe.root J n (g J) 0) := by
    filter_upwards [eventually_ge_atTop (2*n),a.eventually self_mem_nhdsWithin] with J h p
    have u : 0 ≤ g J := (show 0 < g J from p).le
    exact ⟨u,Bethe.root_solves hn h u (left_mem_Icc.mpr zero_le_one)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' c tendsto_const_nhds ?_ ?_
  · filter_upwards [f] with J p
    have h := (p.2.error p.1 (left_mem_Icc.mpr zero_le_one)).2
    unfold frequency at h
    linarith
  filter_upwards [f] with J p
  linarith [(p.2.error p.1 (left_mem_Icc.mpr zero_le_one)).1,p.2.pos]

theorem scaled_middle {u : ℝ}
    (a : Tendsto (fun J : ℕ => J*x J) atTop (𝓝 u))
    (b : Tendsto (fun J : ℕ => J*y J) atTop (𝓝 u)) (g : ℕ → ℝ) :
    Tendsto (fun J : ℕ => J*middle J (g J) (x J) (y J)) atTop (𝓝 u) := by
  have h := a.min b
  have k := a.max b
  rw [min_self] at h
  rw [max_self] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h k ?_ ?_
  · intro J
    dsimp only
    rw [← mul_min_of_nonneg _ _ (Nat.cast_nonneg J)]
    exact mul_le_mul_of_nonneg_left (middle_mem _ _ _ _).1 (Nat.cast_nonneg _)
  intro J
  dsimp only
  rw [← mul_max_of_nonneg _ _ (Nat.cast_nonneg J)]
  exact mul_le_mul_of_nonneg_left (middle_mem _ _ _ _).2 (Nat.cast_nonneg _)

theorem running_slope (a : Tendsto g atTop (𝓝 0))
    (b : Tendsto (fun J : ℕ => J*x J) atTop (𝓝 (phaseSize n)))
    (c : Tendsto (fun J : ℕ => J*y J) atTop (𝓝 (phaseSize n))) :
    Tendsto (fun J : ℕ => slopeFactor J (g J) (x J) (y J)/J) atTop (𝓝 1) := by
  have t := scaled_middle b c g
  have m := aspect_limit (K := id) (G := g) (small_angle tendsto_id t)
    (running_freq tendsto_id a t)
  have l := ((m.const_sub 2).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
  rw [add_zero] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with J h
  rw [slopeFactor,id_eq]
  field_simp
  ring

theorem running_transfer (a : Tendsto g atTop (𝓝 0))
    (b : Tendsto (fun J : ℕ => J*x J) atTop (𝓝 (phaseSize n)))
    (c : Tendsto (fun J : ℕ => J*y J) atTop (𝓝 (phaseSize n))) :
    Tendsto (fun J : ℕ => transfer J (g J) (x J) (y J)) atTop (𝓝 (-(n:ℝ)^6/2)) := by
  have t := gain_limit b c (small_angle tendsto_id b) (small_angle tendsto_id c)
    (running_freq tendsto_id a b) (running_freq tendsto_id a c)
    (by simp) zero_lt_one zero_lt_one
  rw [show gain (phaseSize n) (phaseSize n) 0 0 1 1 = -(n:ℝ)^6/2 by
    rw [gain,phaseSize,zero_add,sub_zero,sinc_zero]
    field_simp
    ring] at t
  exact t

end
end Theory.PlaneWave.BES
