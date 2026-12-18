import math.WilsonRigidity
import math.SmallScaleResponse

/-!
# Short-distance growth enforces strict variation of the effective mass
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Topology Filter WilsonRadial WilsonLaplace Real


variable (A : Data) {C : ℝ}

theorem x_falls : AntitoneOn A.X (Ioi 0) :=
  decreasing A.dx fun r p =>
    neg_nonpos.mpr (add_nonneg (A.subharmonic _ p)
      (mul_nonneg (by positivity) (A.down _ p)))

def second (t : ℝ) := A.L t + 7/t * A.X t

theorem second_falls : AntitoneOn A.second (Ioi 0) := by
  intro r b s d h
  have p := mem_Ioi.mp b
  exact add_le_add (A.lap_anti b d h) (mul_le_mul
    (div_le_div_of_nonneg_left (by norm_num) p h) (A.x_falls b d h) (A.down _ d)
    (by positivity))

theorem scaled_x (h : Tendsto (fun t => t^8 * A.Y t) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun t => t^9 * A.X t) (𝓝[>] 0) (𝓝 (8*C)) := by
  simpa using PressureSlope.inverse_derivative A.dy A.x_falls h

theorem scaled_lap (h : Tendsto (fun t => t^8 * A.Y t) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun t => t^10 * A.L t) (𝓝[>] 0) (𝓝 (16*C)) := by
  have x := A.scaled_x h
  have v := PressureSlope.inverse_derivative (a:=A.second) A.dx A.second_falls x
  have j := v.sub (x.const_mul 7)
  rw [show ((9:ℕ):ℝ) * (8*C) - 7*(8*C) = 16*C by ring] at j
  refine j.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t p
  have u := mem_Ioi.mp p
  dsimp [second]
  field_simp
  ring

theorem scaled_mass (p : 0 < C)
    (h : Tendsto (fun t => t^8 * A.Y t) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun t => t * A.localMass t) (𝓝[>] 0) (𝓝 4) := by
  have v := ((A.scaled_lap h).div h p.ne').sqrt
  rw [mul_div_cancel_right₀ _ p.ne',show √(16:ℝ) = 4 by norm_num] at v
  refine v.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t b
  have q := mem_Ioi.mp b
  have u := A.pos _ q
  dsimp
  rw [← A.mass_eq q,show (t^10 * (A.localMass t ^ 2 * A.Y t)) / (t^8 * A.Y t) =
    (t*A.localMass t)^2 by field_simp]
  exact sqrt_sq (mul_nonneg q.le (A.mass_nonneg _))

theorem mass_diverges (p : 0 < C)
    (h : Tendsto (fun t => t^8 * A.Y t) (𝓝[>] 0) (𝓝 C)) :
    Tendsto A.localMass (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun m => ?_
  have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have v := A.scaled_mass p h
  filter_upwards [self_mem_nhdsWithin, (z.mul_const m).eventually
    (gt_mem_nhds (by norm_num : 0*m < 2)),
    v.eventually (lt_mem_nhds (by norm_num : (2:ℝ) < 4))] with t q b e
  exact le_of_mul_le_mul_left ((lt_trans b e).le) (mem_Ioi.mp q)

theorem mass_strict (g : Propagates A) (p : 0 < C)
    (h : Tendsto (fun t => t^8 * A.Y t) (𝓝[>] 0) (𝓝 C)) :
    StrictAntiOn A.localMass (Ioi 0) := by
  refine g.dichotomy.resolve_left fun f => ?_
  obtain ⟨r,u,z⟩ := (((A.mass_diverges p h).eventually (eventually_gt_atTop A.rate)).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact u.ne (f r z).symm

theorem above_rate (g : Propagates A) (p : 0 < C)
    (h : Tendsto (fun t => t^8 * A.Y t) (𝓝[>] 0) (𝓝 C)) {r : ℝ} (b : 0 < r) :
    A.rate < A.localMass r :=
  (A.rate_le (by linarith : 0 < r+1)).trans_lt
    (A.mass_strict g p h b (by simp only [mem_Ioi]; linarith) (lt_add_one _))

theorem gram_strict (g : Propagates A) (p : 0 < C)
    (h : Tendsto (fun t => t^8 * A.Y t) (𝓝[>] 0) (𝓝 C)) {r : ℝ} (b : 0 < r) :
    A.L r ^ 2 < A.Y r * A.Z r := by
  refine (A.gram r b).lt_of_ne fun e => ?_
  have q : 0 < r+1 := by linarith
  exact (A.mass_strict g p h b q (lt_add_one _)).ne
    (congrArg Real.sqrt (g.equality b e q))


theorem wronskian_strict (g : Propagates A) (p : 0 < C)
    (h : Tendsto (fun t => t^8 * A.Y t) (𝓝[>] 0) (𝓝 C)) {r : ℝ} (b : 0 < r) :
    A.wronskian r < 0 := by
  have m : StrictMonoOn A.wronskian (Ioi 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi _)
      (f':=fun t => t^7 * (A.Y t * A.Z t - A.L t^2))
      (fun t q => (A.wronskian_diff q).continuousAt.continuousWithinAt)
      (fun t q => (A.wronskian_diff (interior_subset q)).hasDerivWithinAt)
    intro t q
    have v : 0 < t := interior_subset q
    exact mul_pos (by positivity) (sub_pos.mpr (A.gram_strict g p h v))
  have q : 0 < r+1 := by linarith
  exact (m b q (lt_add_one _)).trans_le (A.wronskian_sign q)


end
end Theory.WilsonInvariant.Data
