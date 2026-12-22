import math.TreeConvolution

/-!
# Exponential clustering at a cutoff-independent positive coupling

The cubic moment in the field equation is the sum of three contractions
minus the connected deficit. Wick subtraction leaves only a *difference*
of diagonal covariances, which is controlled together with all other
matrix entries by continuity from zero coupling.
-/
namespace Theory.UniformClustering
open Real QuarticLattice MassiveGreen TorusDecay Finset StableTilt Matrix
open TwoPointComparison TreeConvolution LatticeSkeleton
open LatticeGriffiths (two)
noncomputable section
variable {n : ℕ} {m t : ℝ} {w : Site n → ℝ}

def remainder (m t : ℝ) (w : Site n → ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :=
  triple m t w hw i j - 3*green m i i*two m t w hw i j

theorem resolvent (hm : 0 < m) (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :
    two m t w hw i j - green m i j =
      -(4*t) * ∑ k, w k * (green m i k * remainder m t w hw k j) := by
  have a : green m i ᵥ* precision n m = Pi.single i 1 := by
    have e : green m i = (precision n m)⁻¹.row i := by
      funext k; exact GreenScales.symmetric hm k i
    rw [e,← single_one_vecMul,vecMul_vecMul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (QuarticLattice.positive n hm).det_pos.ne'),
      vecMul_one]
  have h := equation hm ht hw j (green m i)
  rw [a] at h
  simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at h
  rw [h,sub_right_comm,sub_self,zero_sub,neg_mul,neg_inj,mul_comm 4 t,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold remainder
  ring

theorem split (m t : ℝ) (hw : ∀ i, 0 ≤ w i) (i j : Site n) :
    remainder m t w hw i j =
      3 * (two m t w hw i i - green m i i) * two m t w hw i j -
        deficit m t w hw i i i j := by
  have e : four m t w hw i i i j = triple m t w hw i j := by
    have p (x : Space n) : SecondGriffiths.pair i i x * SecondGriffiths.pair i j x =
        (x i)^3*x j := by unfold SecondGriffiths.pair; ring
    simp_rw [four,p,triple]
  simp only [remainder,deficit,e,exchange m t hw j i]
  ring

theorem continuation {I : Type} [Fintype I] [Nonempty I]
    (f : I → ℝ → ℝ) (ht : 0 ≤ t) (c : ∀ i, ContinuousOn (f i) (Set.Ici 0))
    (z : ∀ i, f i 0 = 0)
    (step : ∀ s ∈ Set.Icc 0 t, (∀ i, f i s ≤ 1) → ∀ i, f i s < 1) :
    ∀ i, f i t ≤ 1 := by
  let g (s : ℝ) := univ.sup' univ_nonempty (fun i => f i s)
  have k : ContinuousOn g (Set.Icc 0 t) :=
    ContinuousOn.finset_sup'_apply (f := f) univ_nonempty
      (fun i _ => (c i).mono Set.Icc_subset_Ici_self)
  have h : g 0 ≤ 1 := sup'_le _ _ (fun i _ => (z i).le.trans zero_le_one)
  intro i
  by_contra! bad
  have w : 1 ≤ g t := bad.le.trans (le_sup' (fun i => f i t) (mem_univ i))
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc ht k (show 1 ∈ Set.Icc (g 0) (g t) from ⟨h,w⟩)
  have p := step s hs (fun j => (le_sup' (fun i => f i s) (mem_univ j)).trans_eq e)
  exact (sup'_lt_iff _).mpr (fun j _ => p j) |>.ne e

theorem diag {D : Site n → Site n → ℝ} (h : Trial m D) (i : Site n) :
    |D i i - green m i i| ≤ 1 := by simpa only [W,TorusDecay.self,zero_div,exp_zero,one_mul] using h i i

end
end Theory.UniformClustering
