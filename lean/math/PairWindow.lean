import math.PairRateLimit
import math.PairDictionary

/-!
# Uniform error of the normalized free creation operator

On the whole energy window up to P the error in replacing the
quadratic trace by vacuum-calibrated creation is bounded by
P/(n²−1) times the norm of the free output.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis OccupationShift FieldGraph
variable {n P : ℕ} (h : 2 ≤ n) {x y z : TowerSpace n}

def Below (P : ℕ) (x : TowerSpace n) : Prop := ∀ i, P < charge i → x i = 0

theorem available (a : Below P x) (S : Shift (Counts n)) : x ∈ (S.operator true).domain := by
  rw [S.domain_up]
  classical
  have f := Finsupp.finite_of_nat_weight_le (size (n := n)) (fun i => by unfold size; omega) P
  apply summable_of_ne_finset_zero (s := f.toFinset)
  intro i hi
  have r : P < charge i := lt_of_not_ge (fun e => hi (f.mem_toFinset.mpr e))
  rw [a i r,mul_zero,norm_zero,zero_pow (by decide)]

theorem ratio_error (a : Counts n) (u : (weights h).Acts true x y)
    (v : (linear h).Acts true x z) :
    y (next h a) - z (next h a) = (relative h a:ℂ) * z (next h a) := by
  have t : y (next h a) = (rate h a:ℂ) * x a := u.up a
  have s : z (next h a) = (linearRate h a:ℂ) * x a := v.up a
  have e : relative h a * linearRate h a = rate h a - linearRate h a := by
    rw [relative,sub_mul,div_mul_cancel₀ _ (linear_pos h a).ne',one_mul]
  rw [t,s,← mul_assoc,← Complex.ofReal_mul,e,Complex.ofReal_sub,sub_mul]

theorem window_bound (a : Below P x) (u : (weights h).Acts true x y)
    (v : (linear h).Acts true x z) :
    ‖y-z‖ ≤ density n P * ‖z‖ := by
  have d : 0 ≤ density n P := by unfold density; positivity
  rw [← Real.norm_of_nonneg d,← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖y i - z i‖ ≤ ‖density n P • z i‖
  by_cases p : i ∈ Set.range (next h)
  · obtain ⟨j,rfl⟩ := p
    rw [ratio_error h j u v,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (relative_nonneg h j),norm_smul,Real.norm_of_nonneg d]
    by_cases le : charge j ≤ P
    · exact mul_le_mul_of_nonneg_right ((bounds h j).1.trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by positivity))) (norm_nonneg _)
    have e : z (next h j) = (linearRate h j:ℂ) * x j := v.up j
    rw [e,a j (lt_of_not_ge le),mul_zero,norm_zero,mul_zero,mul_zero]
  rw [u.missing i p,v.missing i p,sub_zero,smul_zero]

theorem matrix_window [NeZero n] (a : Below P x) :
    ∃ w z, (fromTower n x,w) ∈ (field matrixState (up h)).graph ∧
      (x,z) ∈ ((linear h).operator true).graph ∧
      ‖w - fromTower n z‖ ≤ density n P * ‖z‖ := by
  have u := ((weights h).operator true).mem_graph ⟨x,available a _⟩
  have v := ((linear h).operator true).mem_graph ⟨x,available a _⟩
  refine ⟨_,_,(fields_match h true _ _).mp u,v,?_⟩
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact window_bound h a (((weights h).graph_pair true _ _).mp u)
    (((linear h).graph_pair true _ _).mp v)

end
end Theory.MatrixOscillator.PairMode
