import FromAxioms.SchwartzMoves

/-!
# Spatial slices of a joint Schwartz test

A slice is a continuous linear function of the joint test. As the
spatial point escapes to infinity it decays faster than every inverse
power in the full Schwartz topology of the remaining variables.
-/
namespace FromAxioms.SchwartzSlice
open Filter Metric SchwartzMap SchwartzMoves
open scoped SchwartzMap Topology
noncomputable section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def incl := ContinuousLinearMap.inr ℝ X Y

theorem isometry (x : Y) : ‖incl (X := X) x‖ = ‖x‖ := by
  change ‖((0:X),x)‖ = _
  simp [Prod.norm_def]

def restrict : 𝓢(X × Y,ℂ) →L[ℂ] 𝓢(Y,ℂ) :=
  compCLMOfAntilipschitz (K := 1) ℂ incl.hasTemperateGrowth
    (fun x y => by simp [edist_dist,dist_eq_norm,← map_sub,isometry])

def slice (x : X) : 𝓢(X × Y,ℂ) →L[ℂ] 𝓢(Y,ℂ) :=
  restrict.comp (compSubConstCLM ℂ (-x,0))

theorem apply (p : 𝓢(X × Y,ℂ)) (x : X) (y : Y) : slice x p y = p (x,y) := by
  change p (0 - -x,y-0) = _
  simp

theorem continuous (p : 𝓢(X × Y,ℂ)) : Continuous (fun x => slice x p) := by
  exact restrict.continuous.comp ((orbit p).comp (continuous_neg.prodMk continuous_const))

theorem derivative (p : 𝓢(X × Y,ℂ)) (n : ℕ) (x : X) (y : Y) :
    ‖iteratedFDeriv ℝ n (slice x p) y‖ ≤ ‖iteratedFDeriv ℝ n p (x,y)‖ := by
  let L := incl (X := X) (Y := Y)
  have b : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun v => by
    rw [one_mul]; exact (isometry (X := X) v).le)
  let q := move (-x,0) p
  change ‖iteratedFDeriv ℝ n (q ∘ L) y‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (q.smooth n) _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => b))).trans ?_
  change ‖iteratedFDeriv ℝ n (fun z => p (z-(-x,0))) (0,y)‖ ≤ _
  rw [iteratedFDeriv_comp_sub,show ((0:X),y)-(-x,0) = (x,y) by ext <;> simp]

theorem weight_bound (p : 𝓢(X × Y,ℂ)) (k n m : ℕ) (x : X) :
    (1+‖x‖)^m * SchwartzMap.seminorm ℝ k n (slice x p) ≤ cost (m+k) n p := by
  have h : 0 < (1+‖x‖)^m := by positivity
  apply (le_div_iff₀' h).mp
  refine seminorm_le_bound ℝ k n _ (div_nonneg (pos _ _ _) h.le) (fun y => ?_)
  apply (le_div_iff₀' h).mpr
  rw [← mul_assoc]
  refine le_trans ?_ (weight (m+k) n p (x,y))
  rw [pow_add]
  have a := norm_fst_le (x,y)
  have b := norm_snd_le (x,y)
  apply mul_le_mul _ (derivative p n x y) (by positivity) (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl a) m)
    (pow_le_pow_left₀ (norm_nonneg y) (b.trans (le_add_of_nonneg_left zero_le_one)) k)
    (by positivity) (by positivity)

theorem decay [ProperSpace X] (p : 𝓢(X × Y,ℂ)) (m : ℕ) :
    Tendsto (fun x : X => (1+‖x‖)^m • slice x p) (cocompact X) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ Y ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε e
  have t : Tendsto (fun x : X => 1+‖x‖) (cocompact X) atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_norm_cocompact_atTop
  filter_upwards [t.eventually (eventually_gt_atTop (cost (m+1+k) n p / ε))] with x h
  rw [sub_zero,schwartzSeminormFamily_apply,map_smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  have i := (div_lt_iff₀ e).mp h
  have a := weight_bound p k n (m+1) x
  rw [pow_succ',mul_assoc] at a
  exact lt_of_mul_lt_mul_left (a.trans_lt i) (by positivity : 0 ≤ 1+‖x‖)

end
end FromAxioms.SchwartzSlice
