import Mathlib
import math.Irreducible

/-!
# The limit of a symmetric second difference

Apply l'Hôpital's rule to the central quotient. The derivative of
the numerator is a difference of first derivatives, so one more
derivative at the centre suffices.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def central (f : ℝ → ℝ) (s h : ℝ) := f (s-h)+f (s+h)-2*f s

theorem central_limit {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    {s k : ℝ} (a : HasDerivAt g k s) :
    Tendsto (fun h => central f s h / h^2) (𝓝[>] (0:ℝ)) (𝓝 k) := by
  have p (x : ℝ) : HasDerivAt (fun h => s+h) 1 x := (hasDerivAt_id' x).const_add _
  have n (x : ℝ) : HasDerivAt (fun h => s-h) (-1) x := (hasDerivAt_id' x).const_sub _
  let u := fun h => g (s+h)-g (s-h)
  have e (x : ℝ) : HasDerivAt (central f s) (u x) x := by
    refine ((((d (s-x)).comp x (n x)).add ((d (s+x)).comp x (p x))).sub_const
      (2*f s)).congr_deriv ?_
    unfold u
    ring
  have m (x : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
    exact ((hasDerivAt_id' x).pow 2).congr_deriv (by norm_num)
  have j : HasDerivAt u (2*k) 0 := by
    have t : HasDerivAt g k (s+0) := by simpa using a
    have q : HasDerivAt g k (s-0) := by simpa using a
    exact ((t.comp 0 (p 0)).sub (q.comp 0 (n 0))).congr_deriv (by ring)
  have v : Tendsto (central f s) (𝓝[>] 0) (𝓝 0) := by
    simpa [show central f s 0 = 0 by unfold central; simp; ring] using
      ((e 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have w : Tendsto (fun h : ℝ => h^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((m 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall e) (Eventually.of_forall m)
    ?_ v w ?_
  · filter_upwards [eventually_mem_nhdsWithin] with h b
    exact mul_ne_zero (by norm_num) (show 0 < h from b).ne'
  have y := ((hasDerivAt_iff_tendsto_slope.mp j).mono_left
    (nhdsGT_le_nhdsNE 0)).div_const 2
  rw [show 2*k/2 = k by ring] at y
  apply y.congr
  intro h
  rw [slope_def_field,show u 0 = 0 by simp [u],sub_zero,sub_zero]
  ring

end
end Theory.WallGradient
