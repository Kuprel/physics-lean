import math.CoupledClock

/-!
# An untimed short-run limit for a time-dependent quantum probe

Two probabilities determine the signed displacement and the
Gaussian width in a chosen direction. At launch the displacement
has unit derivative. The leading change of width determines the
instantaneous tidal force even if other directions mix with it.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open Matrix JacobiEvolution Coupled Weyl Weyl.Model WithLp
open scoped Matrix.Norms.Operator

theorem second {f g : ℝ → ℝ} {c : ℝ} (h : ∀ t, HasDerivAt f (2*g t) t)
    (k : HasDerivAt g c 0) (z : g 0 = 0) :
    Tendsto (fun t => (f t - f 0)/t^2) (𝓝[≠] 0) (𝓝 c) := by
  have p : Tendsto (fun t => g t/t) (𝓝[≠] 0) (𝓝 c) := by
    have v := k.tendsto_slope
    rw [show slope g 0 = fun t => g t/t by funext t; rw [slope_def_field,z,sub_zero,sub_zero]] at v
    exact v
  refine HasDerivAt.lhopital_zero_nhdsNE (f:=fun t => f t-f 0) (g:=fun t => t^2)
    (f':=fun t => 2*g t) (g':=fun t => 2*t)
    (Eventually.of_forall fun t => (h t).sub_const _) (Eventually.of_forall fun t => ?_)
    ?_ ?_ ?_ ?_
  · simpa using! ((hasDerivAt_id' t).pow 2)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) ht
  · simpa using! (((h 0).continuousAt.tendsto.sub_const (f 0)).mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ)))
  · simpa using! (((continuousAt_id (x:=(0:ℝ))).pow 2).tendsto.mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ)))
  simpa only [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using p

variable {m : ℕ} [NeZero m] (F : Tidal m) (i : Fin m)

theorem displacement :
    Tendsto (fun t => B F t i i/t) (𝓝[≠] 0) (𝓝 1) := by
  have k := (rate i F 0).tendsto_slope
  rw [(start i F).2] at k
  rw [show slope (coordinate i F) 0 = fun t => coordinate i F t/t by
    funext t; rw [slope_def_field,(start i F).1,sub_zero,sub_zero]] at k
  exact k

theorem expansion :
    Tendsto (fun t => (F.width 0 t i i - 1)/t^2) (𝓝[≠] 0) (𝓝 (1-F.K 0 i i)) := by
  let f (t : ℝ) := F.width 0 t i i
  let g (t : ℝ) := F.cross 0 t i i
  have h (t : ℝ) : HasDerivAt f (2*g t) t := by
    have u := (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp (F.width_rate 0 t) i i
    simpa only [two_mul,Matrix.add_apply,Matrix.transpose_apply] using! u
  obtain ⟨a,b,c⟩ := F.start 0
  have d : HasDerivAt g (1-F.K 0 i i) 0 := by
    have v := (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp (F.cross_rate 0 0) i i
    simpa only [c,a,mul_one,Matrix.sub_apply,one_apply_eq] using! v
  have v := second h d (by simp [g,b])
  simpa only [f,a,one_apply_eq] using v

omit [NeZero m] in
theorem row_norm (t : ℝ) :
    ‖pulled (A F t) (B F t) i‖^2 = F.width 0 t i i := by
  rw [pulled,prod_norm_sq_eq_of_L2]
  simp [point,unitAxis,EuclideanSpace.norm_sq_eq,Matrix.toLpLin_apply,
    Real.norm_eq_abs,sq_abs,Tidal.width,A,B,Matrix.mul_apply,add_comm]
  simp only [sq]

end
end Theory.EventGeometry.Crossing
