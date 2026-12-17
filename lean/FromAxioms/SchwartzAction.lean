import FromAxioms.SchwartzSlope

/-!
# Continuity of pullback by a moving linear equivalence

On a bounded ball, joint continuity gives convergence of each
derivative uniformly. One additional spatial weight controls the
complement. The constants depend only on the two operator norms.
-/
namespace FromAxioms.SchwartzAction
open Filter Topology Set Metric SchwartzMap
open BulkDistribution (Test Plane)
noncomputable section

def pull (L : Plane ≃L[ℝ] Plane) := compCLMOfContinuousLinearEquiv ℝ L (F := ℝ)

theorem read (L : Plane ≃L[ℝ] Plane) (f : Test) (x : Plane) :
    pull L f x = f (L x) := rfl

def cost (L : Plane ≃L[ℝ] Plane) (f : Test) (k n : ℕ) :=
  ‖L.symm.toContinuousLinearMap‖^k * ‖L.toContinuousLinearMap‖^n * SchwartzMap.seminorm ℝ k n f

theorem bound (L : Plane ≃L[ℝ] Plane) (f : Test) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (pull L f) ≤ cost L f k n := by
  let A := L.toContinuousLinearMap
  let B := L.symm.toContinuousLinearMap
  refine seminorm_le_bound ℝ k n _ (mul_nonneg (by positivity) (apply_nonneg _ _)) fun x => ?_
  have a : ‖x‖ ≤ ‖B‖ * ‖A x‖ := by
    simpa only [B,A,ContinuousLinearEquiv.coe_coe,L.symm_apply_apply] using B.le_opNorm (A x)
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (f ∘ A) x‖ ≤ _
  rw [A.iteratedFDeriv_comp_right (f.smooth n) x le_rfl]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) a k)
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_seminorm ℝ k n f (A x)) (by positivity :
    0 ≤ ‖B‖^k * ‖A‖^n))
  exact le_of_eq (by ring)

variable (L : ℝ → Plane ≃L[ℝ] Plane)
  (a : Continuous (fun s => (L s).toContinuousLinearMap))
  (b : Continuous (fun s => (L s).symm.toContinuousLinearMap))

include a in
theorem joint (f : Test) (n : ℕ) :
    Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ n (pull (L p.1) f) p.2) := by
  let A := fun p : ℝ × Plane => (L p.1).toContinuousLinearMap
  let H := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => Plane) (fun _ => Plane) ℝ
  have c : Continuous A := a.comp continuous_fst
  have d : Continuous (fun p => H (fun _ => A p)) :=
    (map_continuous H).comp (continuous_pi fun _ => c)
  have v := d.clm_apply ((f.smooth n).continuous_iteratedFDeriv'.comp
    (c.clm_apply continuous_snd))
  refine v.congr fun p => ?_
  change _ = iteratedFDeriv ℝ n (f ∘ A p) p.2
  rw [(A p).iteratedFDeriv_comp_right (f.smooth n) _ le_rfl]
  rfl

include a b in
theorem continuous (f : Test) : Continuous (fun t => pull (L t) f) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rw [ContinuousAt,(schwartz_withSeminorms ℝ Plane ℝ).tendsto_nhds]
  rintro ⟨k,n⟩ ε p
  let F := fun r => pull (L r) f - pull (L s) f
  let C := fun r => cost (L r) f (k+1) n + cost (L s) f (k+1) n
  have c : Continuous C := by unfold C cost; fun_prop
  have m (r : ℝ) : SchwartzMap.seminorm ℝ (k+1) n (F r) ≤ C r :=
    (map_sub_le_add (SchwartzMap.seminorm ℝ (k+1) n) _ _).trans
      (add_le_add (bound _ _ _ _) (bound _ _ _ _))
  let R := (C s + 1)/(ε/2)
  have u : Continuous (fun q : ℝ × Plane => ‖q.2‖^k * ‖iteratedFDeriv ℝ n (F q.1) q.2‖) := by
    have e (q : ℝ × Plane) : iteratedFDeriv ℝ n (F q.1) q.2 =
        iteratedFDeriv ℝ n (pull (L q.1) f) q.2 - iteratedFDeriv ℝ n (pull (L s) f) q.2 :=
      iteratedFDeriv_sub_apply ((pull (L q.1) f).smooth n).contDiffAt
        ((pull (L s) f).smooth n).contDiffAt
    simp_rw [e]
    exact (continuous_snd.norm.pow k).mul ((joint L a f n).sub
      ((joint L a f n).comp (continuous_const.prodMk continuous_snd))).norm
  have v : ∀ᶠ r in 𝓝 s, ∀ x ∈ closedBall (0 : Plane) R,
      ‖x‖^k * ‖iteratedFDeriv ℝ n (F r) x‖ < ε/2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually (fun x _ =>
      (u.tendsto (s,x)).eventually_lt_const ?_)
    simp [F,half_pos p]
  filter_upwards [v,(c.tendsto s).eventually_lt_const (lt_add_one (C s))] with r hr h
  refine lt_of_le_of_lt (seminorm_le_bound ℝ k n (F r) (half_pos p).le (fun x => ?_)) (half_lt_self p)
  by_cases q : ‖x‖ ≤ R
  · exact (hr x (by rwa [mem_closedBall,dist_zero_right])).le
  have e := (le_seminorm ℝ (k+1) n (F r) x).trans (m r)
  rw [pow_succ',mul_assoc] at e
  have j : 0 ≤ C s := (apply_nonneg _ _).trans (m s)
  have w : 0 < R := div_pos (by positivity) (half_pos p)
  have y := lt_of_not_ge q
  apply le_of_mul_le_mul_left _ (w.trans y)
  exact e.trans (h.trans ((div_lt_iff₀ (half_pos p)).mp y)).le

end
end FromAxioms.SchwartzAction
