import FromAxioms.MomentumEndpoint

/-!
# Uniform Schwartz estimates for energy slices

Restrict a joint test to each energy line. Every continuous seminorm
of the restriction MomentumEndpoint.decays at least as fast as (1 + ‖k‖)⁻⁴, with a
bound by a finite collection of joint Schwartz seminorms.
-/
namespace FromAxioms.EnergySlice
noncomputable section
open CausalPole FreePropagators MomentumEndpoint
open scoped SchwartzMap

abbrev Mom := Space × ℝ
abbrev Joint := 𝓢(Mom, ℂ)

def atK (k : Space) : Joint →L[ℂ] Test :=
  SchwartzMap.compCLM ℂ (g := fun t : ℝ => (k,t)) (by
    have hg := (Function.HasTemperateGrowth.const (E := ℝ) ((k,0) : Mom)).add
      (ContinuousLinearMap.inr ℝ Space ℝ).hasTemperateGrowth
    convert hg using 1
    ext1 t
    simp)
    ⟨1,1,fun t => by
      simp only [one_mul,pow_one,Prod.norm_def]
      exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)⟩

@[simp] theorem atK_apply (k : Space) (f : Joint) (t : ℝ) : atK k f t = f (k,t) := rfl

theorem deriv_le (f : Joint) (k : Space) (t : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (atK k f) t‖ ≤ ‖iteratedFDeriv ℝ n f (k,t)‖ := by
  let L := ContinuousLinearMap.inr ℝ Space ℝ
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖((0 : Space),x)‖ ≤ _
    simp [Prod.norm_def]
  have h : ⇑(atK k f) = (fun z : Mom => f ((k,0) + z)) ∘ L := by
    ext1 s
    simp [L,ContinuousLinearMap.inr_apply]
  have hc : ContDiff ℝ n (fun z : Mom => f ((k,0) + z)) :=
    (f.smooth n).comp (contDiff_const.add contDiff_id)
  rw [h,L.iteratedFDeriv_comp_right hc t le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left,show (k,0) + L t = (k,t) by simp [L]]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)

theorem restrict_bound (s : Finset (ℕ × ℕ)) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Joint, ∀ k : Space,
      s.sup (schwartzSeminormFamily ℂ ℝ ℂ) (atK k f) ≤
      MomentumEndpoint.decay k * (C * S.sup (schwartzSeminormFamily ℂ Mom ℂ) f) := by
  let M := (s.sup Prod.fst + 4, s.sup Prod.snd)
  refine ⟨Finset.Iic M,2 ^ M.1,by positivity,fun f k => ?_⟩
  unfold MomentumEndpoint.decay
  apply Seminorm.finset_sup_apply_le (by positivity)
  rintro ⟨r,n⟩ hi
  have hr : r + 4 ≤ M.1 := Nat.add_le_add_right (Finset.le_sup (f := Prod.fst) hi) 4
  have hn : n ≤ M.2 := Finset.le_sup (f := Prod.snd) hi
  refine SchwartzMap.seminorm_le_bound ℂ r n _ (by positivity) fun t => ?_
  rw [← div_eq_inv_mul,le_div_iff₀' (by positivity),← mul_assoc]
  refine le_trans ?_ (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) hr hn f (k,t))
  rw [add_comm r,pow_add]
  have hk : ‖k‖ ≤ ‖(k,t)‖ := le_max_left _ _
  have ht : ‖t‖ ≤ 1 + ‖(k,t)‖ := le_trans (le_max_right ‖k‖ ‖t‖)
    (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul (mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity))
    (deriv_le f k t n) (by positivity) (by positivity)

theorem uniform (q : Seminorm ℂ Test) (hq : Continuous q) :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Joint, ∀ k : Space,
      q (atK k f) ≤ MomentumEndpoint.decay k *
        (C * S.sup (schwartzSeminormFamily ℂ Mom ℂ) f) := by
  obtain ⟨s,c,_,hs⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q hq
  obtain ⟨S,C,hC,h⟩ := restrict_bound s
  refine ⟨S,c*C,by positivity,fun f k => (Seminorm.le_def.mp hs _).trans ?_⟩
  rw [_root_.smul_apply,NNReal.smul_def,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (h f k) c.coe_nonneg).trans_eq (by ring)

end
end FromAxioms.EnergySlice
