import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Moving a Schwartz source

Translation has polynomial growth in each Schwartz seminorm. A mean
value estimate on the ball about each evaluation point gives continuity
in the displacement and the test function jointly.
-/
namespace FromAxioms.SchwartzMoves
open Filter Topology Metric SchwartzMap
open scoped SchwartzMap ContDiff
noncomputable section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def move (x : X) (f : 𝓢(X,Y)) : 𝓢(X,Y) := compSubConstCLM ℝ x f

def cost (k n : ℕ) (f : 𝓢(X,Y)) :=
  2^k * (Finset.Iic (k,n)).sup (schwartzSeminormFamily ℝ X Y) f

theorem pos (k n : ℕ) (f : 𝓢(X,Y)) : 0 ≤ cost k n f :=
  mul_nonneg (by positivity) (apply_nonneg _ _)

theorem weight (k n : ℕ) (f : 𝓢(X,Y)) (x : X) :
    (1+‖x‖)^k * ‖iteratedFDeriv ℝ n f x‖ ≤ cost k n f :=
  one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n)) le_rfl le_rfl f x

theorem growth (k n : ℕ) (f : 𝓢(X,Y)) (a : X) :
    SchwartzMap.seminorm ℝ k n (move a f) ≤ (1+‖a‖)^k * cost k n f := by
  refine seminorm_le_bound ℝ k n _ (mul_nonneg (by positivity) (pos k n f)) (fun x => ?_)
  have h : ‖x‖ ≤ (1+‖a‖)*(1+‖x-a‖) := by
    linarith only [norm_le_norm_sub_add x a,mul_nonneg (norm_nonneg a) (norm_nonneg (x-a))]
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (fun z => f (z-a)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h k)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight k n f _) (by positivity)

theorem change_bound (k n : ℕ) (f : 𝓢(X,Y)) {a : X} (q : ‖a‖ ≤ 1) :
    SchwartzMap.seminorm ℝ k n (move a f - f) ≤ 2^k*cost k (n+1) f*‖a‖ := by
  let B := 2^k*cost k (n+1) f
  have p : 0 ≤ B := mul_nonneg (by positivity) (pos _ _ _)
  refine seminorm_le_bound ℝ k n _ (mul_nonneg p (norm_nonneg a)) (fun x => ?_)
  have d : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    ContDiff.differentiable_iteratedFDeriv (m := n)
      (by exact_mod_cast Nat.lt_succ_self n) (f.smooth (n+1))
  have b (y : X) (hy : y ∈ closedBall x 1) :
      ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ B/(1+‖x‖)^k := by
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hy
    have j : 1+‖x‖ ≤ 2*(1+‖y‖) := by linarith [norm_le_norm_sub_add x y,norm_nonneg y]
    rw [norm_fderiv_iteratedFDeriv]
    apply (le_div_iff₀' (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j k)
      (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight k (n+1) f y) (by positivity)
  have t := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => d y) b
    (convex_closedBall x 1) (mem_closedBall_self zero_le_one)
    (show x-a ∈ closedBall x 1 by simpa [mem_closedBall,dist_eq_norm] using q)
  rw [sub_right_comm x a x,sub_self,zero_sub,norm_neg] at t
  have e : iteratedFDeriv ℝ n (move a f - f : 𝓢(X,Y)) x =
      iteratedFDeriv ℝ n f (x-a) - iteratedFDeriv ℝ n f x := by
    rw [← iteratedFDeriv_comp_sub]
    exact iteratedFDeriv_sub_apply ((move a f).smooth n).contDiffAt (f.smooth n).contDiffAt
  rw [e]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
    (norm_nonneg _)).trans ?_
  apply (le_div_iff₀' (by positivity)).mp
  rw [mul_div_right_comm]
  exact t

theorem at_zero (f : 𝓢(X,Y)) : Tendsto (fun a => move a f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ X Y).tendsto_nhds]
  rintro ⟨k,n⟩ ε p
  have t : Tendsto (fun a : X => 2^k * cost k (n+1) f * ‖a‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : X)).const_mul (2^k * cost k (n+1) f)
  filter_upwards [t.eventually_lt_const p,ball_mem_nhds (0 : X) zero_lt_one] with a ha h
  rw [mem_ball,dist_zero_right] at h
  exact (change_bound k n f h.le).trans_lt ha

theorem orbit (f : 𝓢(X,Y)) : Continuous (fun a => move a f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have t : Tendsto (fun a : X => a-x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.tendsto x).sub_const x
  refine ((at_zero (move x f)).comp t).congr (fun a => ?_)
  simp only [Function.comp_apply,move,compSubConstCLM_comp,add_sub_cancel]

theorem joint : Continuous (fun p : X × 𝓢(X,Y) => move p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have a : Tendsto (fun p : X × 𝓢(X,Y) => p.2-z.2) (𝓝 z) (𝓝 0) := by
    simpa using (continuous_snd.tendsto z).sub_const z.2
  have b : Tendsto (fun p : X × 𝓢(X,Y) => move p.1 (p.2-z.2)) (𝓝 z) (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ X Y).tendsto_nhds]
    rintro ⟨k,n⟩ ε p
    have c : Continuous (cost k n (X := X) (Y := Y)) :=
      continuous_const.mul (Seminorm.continuous_finsetSup (fun i _ =>
        (schwartz_withSeminorms ℝ X Y).continuous_seminorm i))
    have y : Tendsto (fun x : X × 𝓢(X,Y) => (1+‖x.1‖)^k * cost k n (x.2-z.2))
        (𝓝 z) (𝓝 0) := by
      simpa only [cost,map_zero,mul_zero,Function.comp_def,Pi.pow_apply,Pi.add_apply] using
        (((continuous_const.add continuous_fst.norm).pow k).tendsto z).mul
          ((c.tendsto 0).comp a)
    filter_upwards [y.eventually_lt_const p] with u hu
    rw [sub_zero]
    exact (growth k n _ _).trans_lt hu
  have t := b.add (((orbit z.2).comp continuous_fst).tendsto z)
  simp only [zero_add,Function.comp_apply] at t
  refine t.congr (fun x => ?_)
  simp only [move,map_sub,sub_add_cancel]

end
end FromAxioms.SchwartzMoves
