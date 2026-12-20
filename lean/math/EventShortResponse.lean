import math.EventRigid

/-!
# Short-interval transfers separate rotations

The launch expansion B(t) = tI - t³K(0)/6 + o(t³) only needs
continuity of the force. Hence a rigid initial force gives a
nonempty open range of usable observations, on both sides of zero.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Filter Set Topology Raychaudhuri
open scoped Matrix.Norms.Operator

variable {m : ℕ} [NeZero m] (F : Tidal m)

theorem launch : B F 0 = 0 ∧ D F 0 = 1 := by
  simp [B,D,JacobiEvolution.J,V,initial F.cont]

theorem first_limit : Tendsto (fun t : ℝ => t⁻¹ • B F t) (𝓝[≠] 0) (𝓝 1) := by
  have e : HasDerivAt (B F) (D F 0) 0 := (deviation F.cont 0 (0,1) 0).velocity
  simpa only [zero_add,(launch F).1,sub_zero,(launch F).2] using! e.tendsto_slope_zero

theorem invertible_near : ∀ᶠ t in 𝓝[≠] (0:ℝ), IsUnit (B F t) := by
  have h := ((continuous_id (X := Screen m)).matrix_det.tendsto 1).comp (first_limit F)
  have d : Tendsto (fun t : ℝ => (t⁻¹ • B F t).det) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def,id_eq,det_one] using! h
  filter_upwards [d.eventually_ne one_ne_zero] with t ht
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  rw [det_smul] at ht
  exact right_ne_zero_of_mul ht

theorem third_limit_entry (i j : Fin m) :
    Tendsto (fun t : ℝ => (B F t i j - t*(1 : Screen m) i j) / t^3)
      (𝓝[≠] 0) (𝓝 (-(F.K 0 i j)/6)) := by
  have b (t : ℝ) : HasDerivAt (fun u => B F u i j) (D F t i j) t :=
    (hasDerivAt_matrix_iff _ _ _).mp (deviation F.cont 0 (0,1) t).velocity i j
  have d (t : ℝ) : HasDerivAt (fun u => D F u i j) (-(F.K t * B F t) i j) t :=
    (hasDerivAt_matrix_iff _ _ _).mp (deviation F.cont 0 (0,1) t).law i j
  have e (t : ℝ) : HasDerivAt (fun u => B F u i j - u*(1 : Screen m) i j)
      (D F t i j - (1 : Screen m) i j) t := by
    simpa only [one_mul] using! (b t).sub ((hasDerivAt_id' t).mul_const ((1 : Screen m) i j))
  have g (t : ℝ) : HasDerivAt (fun u : ℝ => u^3) (3*t^2) t := by
    simpa using! (hasDerivAt_id' t).pow 3
  have k (t : ℝ) : HasDerivAt (fun u : ℝ => 3*u^2) (6*t) t := by
    apply (((hasDerivAt_id' t).pow 2).const_mul 3).congr_deriv
    norm_num; ring
  have z (t : ℝ) := (d t).sub_const ((1 : Screen m) i j)
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall e)
    (Eventually.of_forall g) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := ht
    positivity
  · simpa only [(launch F).1,zero_mul,sub_zero,Matrix.zero_apply] using!
      (e 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  · simpa using! (g 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall z)
    (Eventually.of_forall k) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) ht
  · simpa only [(launch F).2,sub_self] using!
      (z 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  · simpa using! (k 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have w := ((F.cont.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).mul (first_limit F)
  rw [mul_one] at w
  have u := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp w i) j
  apply (u.neg.div_const 6).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t ≠ 0 := ht
  rw [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  field_simp

theorem third_limit :
    Tendsto (fun t : ℝ => (t^3)⁻¹ • (B F t - t • (1 : Screen m))) (𝓝[≠] 0)
      (𝓝 ((-1/6:ℝ) • F.K 0)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,div_eq_inv_mul,neg_mul,
    mul_neg,one_mul,mul_assoc] using! third_limit_entry F i j

theorem good_near (r : Rigid (F.K 0)) : ∀ᶠ t in 𝓝[≠] (0:ℝ), Good (sample F t) := by
  have h := (third_limit F).eventually
    (rigid_open.eventually_mem (r.scale (by norm_num : (-1/6:ℝ) ≠ 0)))
  filter_upwards [invertible_near F,h] with t u v
  exact good_iff.mpr ⟨u,Rigid.of_affine v⟩

end
end Theory.JacobiEvolution.Coupled.Full
