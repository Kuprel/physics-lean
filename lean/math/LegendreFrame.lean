import math.RaisedHarmonics

/-!
# All Legendre scores at a vector optimum

Starting from the constant kernel, the raising operation constructs
a smooth finite Gram factorization in every degree. This proves the
absolute score bound for every positive degree, for all real linear
functionals and all finite numbers of settings.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section
open scoped ContDiff

def SmoothGram (p : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → Vec → ℝ),
    (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∀ x y : Dir, ∑ i, f i x.val * f i y.val = p (dp x.val y.val)

theorem smooth_features {p : ℝ → ℝ} {ι : Type} [Fintype ι] {f : ι → Vec → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ x y : Dir,
      ∑ i, f i x.val*f i y.val = p (dp x.val y.val)) :
    Features p f (fun i => fderiv ℝ (f i)) :=
  ⟨fun i x => ((hf i).differentiable (by simp) x.val).hasFDerivAt,hg⟩

theorem raise_gram {n : ℕ} (h : SmoothGram (P n)) : SmoothGram (P (n+1)) := by
  obtain ⟨ι,inst,f,hf,hg⟩ := h
  let D := fun i => fderiv ℝ (f i)
  let b := ((n:ℝ)+1)*(2*(n:ℝ)+1)
  have pos : 0 < b := by unfold b; positivity
  let g := fun ki : Fin 3 × ι => fun x => raiseRaw n f D ki.1 ki.2 x / Real.sqrt b
  refine ⟨Fin 3 × ι,inferInstance,g,?_,?_⟩
  · rintro ⟨k,i⟩
    have hd : ContDiff ℝ ∞ (D i) := (hf i).fderiv_right (by simp)
    have hp := hd.clm_apply (proj_smooth k)
    have hc := hf i
    change ContDiff ℝ ∞ (fun x : Vec => (((n:ℝ)+1)*x k*f i x - D i x (proj x k))/Real.sqrt b)
    exact ((show ContDiff ℝ ∞ (fun x : Vec => ((n:ℝ)+1)*x k*f i x) by fun_prop).sub hp).div_const _
  intro x y
  rw [Fintype.sum_prod_type]
  unfold g
  simp_rw [div_mul_div_comm,← pow_two (Real.sqrt b),Real.sq_sqrt pos.le,← Finset.sum_div]
  have eq := weighted (smooth_features hf hg) x y
  change (∑ k, ∑ i, raiseRaw n f D k i x.val * raiseRaw n f D k i y.val)/b = _
  exact (div_eq_iff pos.ne').mpr (eq.trans (mul_comm _ _))

theorem gram (n : ℕ) : SmoothGram (P n) := by
  induction n with
  | zero => exact ⟨Unit,inferInstance,fun _ _ => 1,fun _ => contDiff_const,by simp⟩
  | succ n ih => exact raise_gram ih

theorem legendre_score {m n : ℕ} {a : Fin m → Dir} {b : Fin n → Dir}
    {F : Table m n →ₗ[ℝ] ℝ} (best : Best F a b) (k : ℕ) (hk : 0 < k) :
    |F (fun i j => P k (dots a b i j))| ≤ F (dots a b) := by
  obtain ⟨ι,inst,f,hf,hg⟩ := gram k
  exact zonal_score (smooth_features hf hg) (legendre k hk) best

end
end Theory.TangentScore
