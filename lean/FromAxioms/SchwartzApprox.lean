import FromAxioms.SchwartzComplete

/-!
# Compact smearing and norm continuity

Dilating one smooth bump gives compact tests with convergence in every
Schwartz seminorm. The last theorem uses completeness of Schwartz space
to prove norm continuity of a linear map from the scalar inner products
against its range. In particular, a fixed unbounded field prefix need
not be treated as a bounded operator.
-/

set_option autoImplicit false

namespace FromAxioms.SchwartzApprox
open Filter Topology SchwartzMap Set
open scoped SchwartzMap ContDiff InnerProductSpace
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [HasContDiffBump X] [FiniteDimensional ℝ X]

def bump : ContDiffBump (0 : X) := ⟨1,2,by norm_num,by norm_num⟩

def shrink (m : ℕ) : X →L[ℝ] X := (1 / (m+1:ℝ)) • ContinuousLinearMap.id ℝ X

omit [HasContDiffBump X] [FiniteDimensional ℝ X] in
theorem shrink_norm (m : ℕ) : ‖shrink (X := X) m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [shrink, _root_.smul_apply, ContinuousLinearMap.id_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  gcongr
  exact (div_le_one (by positivity)).mpr (by simp)

def window (m : ℕ) : X → ℝ := ⇑(bump (X := X)) ∘ shrink m

omit [FiniteDimensional ℝ X] in
theorem smooth (m : ℕ) : ContDiff ℝ ∞ (window (X := X) m) :=
  ((bump (X := X)).contDiff (n := ⊤)).comp (shrink m).contDiff

theorem compact_window (m : ℕ) : HasCompactSupport (window (X := X) m) :=
  (bump (X := X)).hasCompactSupport.comp_smul (c := 1/(m+1:ℝ)) (by positivity)

def truncate (f : 𝓢(X,ℂ)) (m : ℕ) : 𝓢(X,ℂ) :=
  ((compact_window m).smul_right (f' := (f : X → ℂ))).toSchwartzMap
    ((smooth m).smul (f.smooth ⊤))

theorem compact_truncate (f : 𝓢(X,ℂ)) (m : ℕ) : HasCompactSupport ⇑(truncate f m) :=
  (compact_window m).smul_right (f' := (f : X → ℂ))

theorem unaltered (f : 𝓢(X,ℂ)) (m : ℕ) {x : X} (hx : ‖x‖ < (m:ℝ)+1) :
    ⇑(truncate f m) =ᶠ[𝓝 x] ⇑f := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have w : shrink m y ∈ Metric.closedBall 0 (bump (X := X)).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right,shrink,_root_.smul_apply,
      ContinuousLinearMap.id_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    change 1/((m:ℝ)+1)*‖y‖ ≤ 1
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_of_lt hy
  change (bump (X := X)) (shrink m y) • f y = f y
  rw [(bump (X := X)).one_of_mem_closedBall w,one_smul]

theorem window_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (x : X), ‖iteratedFDeriv ℝ n (window m) x‖ ≤ C := by
  obtain ⟨C,h⟩ := ((bump (X := X)).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (((bump (X := X)).contDiff (n := ⊤)).continuous_iteratedFDeriv (mod_cast le_top))
  refine ⟨C,(norm_nonneg _).trans (h 0),fun m x => ?_⟩
  rw [window, ContinuousLinearMap.iteratedFDeriv_comp_right _ ((bump (X := X)).contDiff (n := ⊤)) _ (mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine le_trans ?_ (h (shrink m x))
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => shrink_norm _))

theorem uniform (f : 𝓢(X,ℂ)) (k n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, SchwartzMap.seminorm ℝ k n (truncate f m - f) ≤ B := by
  choose C p h using window_bound (X := X)
  let K := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*C i*SchwartzMap.seminorm ℝ k (n-i) f
  have kp : 0 ≤ K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (p i)) (apply_nonneg _ _)
  refine ⟨K + SchwartzMap.seminorm ℝ k n f,add_nonneg kp (apply_nonneg _ _),fun m => ?_⟩
  refine (map_sub_le_add (SchwartzMap.seminorm ℝ k n) _ _).trans (add_le_add ?_ le_rfl)
  refine seminorm_le_bound ℝ k n _ kp fun x => ?_
  have d := norm_iteratedFDeriv_smul_le (smooth m) (f.smooth ⊤) x (n := n) (mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ ‖x‖^k)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h i m x) (by positivity))
    (le_seminorm ℝ k (n-i) f x) (by positivity) (mul_nonneg (by positivity) (p i))

theorem converges (f : 𝓢(X,ℂ)) : Tendsto (truncate f) atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ X ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε he
  obtain ⟨B,hb,a⟩ := uniform f (k+1) n
  have t : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)*B) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const B
  filter_upwards [t.eventually_lt_const he] with m hm
  rw [schwartzSeminormFamily_apply]
  refine lt_of_le_of_lt (seminorm_le_bound ℝ _ _ _ (by positivity) ?_) hm
  intro x
  by_cases b : ‖x‖ < (m:ℝ)+1
  · have q : iteratedFDeriv ℝ n (truncate f m - f : 𝓢(X,ℂ)) x =
        iteratedFDeriv ℝ n (truncate f m) x - iteratedFDeriv ℝ n f x :=
      iteratedFDeriv_sub_apply ((truncate f m).smooth n).contDiffAt (f.smooth n).contDiffAt
    rw [q,((unaltered f m b).iteratedFDeriv ℝ n).eq_of_nhds,sub_self,norm_zero,mul_zero]
    positivity
  rw [one_div,le_inv_mul_iff₀ (by positivity)]
  have r := (le_seminorm ℝ (k+1) n (truncate f m - f) x).trans (a m)
  rw [pow_succ, mul_comm (‖x‖^k),mul_assoc] at r
  exact (mul_le_mul_of_nonneg_right (le_of_not_gt b) (by positivity)).trans r

end
end FromAxioms.SchwartzApprox

namespace FromAxioms.SchwartzApprox
open Filter Topology SchwartzMap Set
open scoped SchwartzMap ContDiff InnerProductSpace
noncomputable section

/-- For a linear map from Schwartz space, continuity of the inner
products against its own range already implies norm continuity. -/
theorem norm_continuous {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : 𝓢(X,ℂ) →ₗ[ℂ] H) (h : ∀ f, Continuous (fun g => ⟪F g, F f⟫_ℂ)) : Continuous F := by
  have : CompleteSpace 𝓢(X,ℂ) := SchwartzComplete.complete
  have : (uniformity 𝓢(X,ℂ)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  let p := (normSeminorm ℂ H).comp F
  have lower : LowerSemicontinuous p := by
    intro f a ha
    change a < ‖F f‖ at ha
    by_cases d : F f = 0
    · rw [d,norm_zero] at ha
      exact Eventually.of_forall fun g => ha.trans_le (norm_nonneg (F g))
    have b := norm_pos_iff.mpr d
    have t : a * ‖F f‖ < ‖⟪F f,F f⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _),sq]
      exact mul_lt_mul_of_pos_right ha b
    filter_upwards [((h f).norm.tendsto f).eventually_const_lt t] with g hg
    exact lt_of_mul_lt_mul_right (hg.trans_le (norm_inner_le_norm (𝕜 := ℂ) _ _)) b.le
  have c : Continuous (fun g => ‖F g‖) := p.continuous_of_lowerSemicontinuous lower
  refine continuous_iff_continuousAt.mpr fun f => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, id_eq, sub_self,map_zero,norm_zero,map_sub] using
    (c.tendsto _).comp ((tendsto_id (x := 𝓝 f)).sub_const f)

end
end FromAxioms.SchwartzApprox
