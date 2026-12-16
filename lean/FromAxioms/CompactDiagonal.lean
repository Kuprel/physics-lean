import FromAxioms.ModeLimits

/-!
# Compact diagonal multipliers on ℓ²

A diagonal multiplier with uniformly vanishing tails is an operator
norm limit of finite sums of maps factoring through the scalar field.
-/
namespace FromAxioms.LatticeSpectrum
noncomputable section
open DiagonalEnergy QuantumField Filter Topology
open scoped InnerProductSpace
open FreeField

variable {J : Type*}

theorem norm_le {x y : Space J} {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, ‖y i‖ ≤ B * ‖x i‖) :
    ‖y‖ ≤ B * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_squared,norm_squared,← tsum_mul_left]
  refine (square_sum y).tsum_le_tsum (fun i => ?_) ((square_sum x).mul_left _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

def multiplier (w : J → ℂ) {B : ℝ} (hb : 0 ≤ B) (hw : ∀ i, ‖w i‖ ≤ B) :
    Space J →L[ℂ] Space J :=
  LinearMap.mkContinuous
    { toFun := fun x => smear x w hw
      map_add' := fun x y => by
        apply lp.ext
        exact funext fun i => add_mul (x i) (y i) (w i)
      map_smul' := fun c x => by
        apply lp.ext
        exact funext fun i => mul_assoc c (x i) (w i) } B fun x =>
    norm_le hb fun i => by
      change ‖x i * w i‖ ≤ _
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

theorem multiplier_apply (w : J → ℂ) {B : ℝ} (hb : 0 ≤ B) (hw : ∀ i, ‖w i‖ ≤ B)
    (x : Space J) (i : J) : multiplier w hb hw x i = x i * w i := rfl

section
variable [DecidableEq J]

def singleMap (i : J) := lp.singleContinuousLinearMap ℂ (fun _ : J => ℂ) 2 i
def extract (i : J) := lp.evalCLM ℂ (fun _ : J => ℂ) 2 i

def project (s : Finset J) : Space J →L[ℂ] Space J :=
  ∑ i ∈ s, (singleMap i).comp (extract i)

theorem project_compact (s : Finset J) : IsCompactOperator ⇑(project s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [project,Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [project,Finset.sum_insert hi]
    have h : IsCompactOperator ⇑(extract i) := (isCompactOperator_id (E := ℂ)).comp_clm (extract i)
    exact (h.clm_comp (singleMap i)).add ih

theorem project_apply (s : Finset J) (x : Space J) (j : J) :
    project s x j = if j ∈ s then x j else 0 := by
  rw [project,sum_apply,lp.coeFn_sum,Finset.sum_apply]
  change (∑ i ∈ s, lp.single 2 i (x i) j) = _
  simp [lp.single_apply,Pi.single_apply]
end


theorem compact_of_tail (T : Space J →L[ℂ] Space J) (s : ℕ → Finset J)
    (h : ∀ n i, i ∉ s n → ∀ x : Space J, ‖T x i‖ ≤ (1/((n:ℝ)+1)) * ‖x i‖) :
    IsCompactOperator ⇑T := by
  classical
  let P := fun n => (project (s n)).comp T
  have hp : ∀ n, ‖P n - T‖ ≤ 1/((n:ℝ)+1) := by
    intro n
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    apply norm_le (by positivity)
    intro i
    change ‖project (s n) (T x) i - T x i‖ ≤ _
    rw [project_apply]
    split
    · rw [sub_self,norm_zero]; positivity
    next hi => rw [zero_sub,norm_neg]; exact h n i hi x
  have ht : Tendsto P atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hp
      (tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop))
  exact isCompactOperator_of_tendsto ht (Eventually.of_forall fun n =>
    (project_compact (s n)).comp_clm T)


end
end FromAxioms.LatticeSpectrum
