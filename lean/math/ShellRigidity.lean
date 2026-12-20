import math.FractionalGram
import math.ScalarSeparation

/-!
# Recovering an exponent from spherical data

The sample locations can be different in the two models. A fit at
a strictly larger exponent would require the new locations to be
affinely independent. In dimension m, m + 2 distinct locations force
the exponent and every scaled chord length. The argument also applies
when the two ambient dimensions differ.
-/
namespace Theory.ShellRigidity
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe FractionalGram Set
open scoped InnerProductSpace

variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x : I → E} {y : I → F} {u v α : ℝ} {d e : ℕ}

def correlation (x : I → E) : Matrix I I ℝ :=
  Matrix.of fun i j => (1+⟪x i,x j⟫_ℝ)/2

theorem bounds (hx : ∀ i, ‖x i‖ = 1) (i j : I) :
    ⟪x i,x j⟫_ℝ ∈ Icc (-1:ℝ) 1 := by
  have h := abs_real_inner_le_norm (x i) (x j)
  rw [hx,hx,mul_one] at h
  exact abs_le.mp h

theorem base_pos (hx : ∀ i, ‖x i‖ = 1) (hu : 0 < u) (i j : I) :
    0 < 1+u*((1-⟪x i,x j⟫_ℝ)/2) := by
  have h := sub_nonneg.mpr (bounds hx i j).2
  positivity

variable [Fintype I]

theorem correlation_valid (hx : ∀ i, ‖x i‖ = 1) (hin : Function.Injective x) :
    Correlation (correlation x) := by
  constructor
  · have e : correlation x = (1/2:ℝ) •
        (Matrix.gram ℝ (fun _ : I => (1:ℝ)) + Matrix.gram ℝ x) := by
      ext i j
      simp [correlation, Matrix.gram_apply]
      ring
    rw [e]
    exact ((Matrix.posSemidef_gram ℝ _).add (Matrix.posSemidef_gram ℝ _)).smul (by norm_num)
  · intro i
    norm_num [correlation,real_inner_self_eq_norm_sq,hx]
  · intro i j
    change 0 ≤ (1+⟪x i,x j⟫_ℝ)/2
    linarith [(bounds hx i j).1]
  intro i j ne
  have k := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hin.ne ne)))
  rw [norm_sub_sq_real,hx,hx] at k
  change (1+⟪x i,x j⟫_ℝ)/2 < 1
  linarith

theorem strict_type (hx : ∀ i, ‖x i‖ = 1) (hin : Function.Injective x)
    (hu : 0 < u) {c : I → ℝ} (hc : c ≠ 0) (hz : ∑ i, c i = 0)
    (ha : α ∈ Ioo (0:ℝ) 1) :
    (∑ i, ∑ j, c i*c j*(1+u*((1-⟪x i,x j⟫_ℝ)/2))^α) < 0 := by
  have ht : u/(1+u) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have cr := correlation_valid hx hin
  have e (i j : I) : (1+u*((1-⟪x i,x j⟫_ℝ)/2))^α =
      (1-u/(1+u)*correlation x i j)^α * (1+u)^α := by
    rw [← Real.mul_rpow (cr.base (Ioo_subset_Ico_self ht) i j).le (by positivity)]
    congr 1
    simp only [correlation,Matrix.of_apply]
    field_simp
    ring
  simp_rw [e,← mul_assoc _ _ ((1+u)^α),← Finset.sum_mul]
  exact mul_neg_of_neg_of_pos (strict cr hc hz ha ht) (by positivity)

theorem affine_zero {c : I → ℝ} (hz : ∑ i, c i = 0) (hy : ∑ i, c i • y i = 0) (v : ℝ) :
    (∑ i, ∑ j, c i*c j*(1+v*((1-⟪y i,y j⟫_ℝ)/2))) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have k : (∑ j, c j * ⟪y i,y j⟫_ℝ) = 0 := by
    simp_rw [← real_inner_smul_right,← inner_sum,hy,inner_zero_right]
  have e (j : I) : c i*c j*(1+v*((1-⟪y i,y j⟫_ℝ)/2)) =
      c i*(1+v/2)*c j - c i*(v/2)*(c j*⟪y i,y j⟫_ℝ) := by ring
  simp_rw [e,Finset.sum_sub_distrib,← Finset.mul_sum,hz,k,mul_zero,sub_zero]

theorem larger_independent (hx : ∀ i, ‖x i‖ = 1) (hin : Function.Injective x)
    (hy : ∀ i, ‖y i‖ = 1) (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (hlt : d < e)
    (fit : ∀ i j, signal d u ((1-⟪x i,x j⟫_ℝ)/2) =
      signal e v ((1-⟪y i,y j⟫_ℝ)/2)) :
    LinearIndependent ℝ (fun i => ((1:ℝ), y i)) := by
  by_contra hh
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hh
  have h0 : c ≠ 0 := fun e => hi (congrFun e i)
  have hz : ∑ i, c i = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hc
  have hsum : ∑ i, c i • y i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hc
  have he := hd.trans hlt
  have ha : (d:ℝ)/e ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)⟩
  have k := strict_type hx hin hu h0 hz ha
  have q (i j : I) := ScalarSeparation.power_ratio (base_pos hy hv i j)
    (base_pos hx hu i j) he (fit i j).symm
  simp_rw [q,affine_zero hz hsum] at k
  exact (lt_irrefl _) k

theorem identify [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hx : ∀ i, ‖x i‖ = 1) (ix : Function.Injective x)
    (hy : ∀ i, ‖y i‖ = 1) (iy : Function.Injective y)
    (dimx : 1 + Module.finrank ℝ E < Fintype.card I)
    (dimy : 1 + Module.finrank ℝ F < Fintype.card I)
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (he : 0 < e)
    (fit : ∀ i j, signal d u ((1-⟪x i,x j⟫_ℝ)/2) =
      signal e v ((1-⟪y i,y j⟫_ℝ)/2)) :
    d = e ∧ ∀ i j, u*(1-⟪x i,x j⟫_ℝ) = v*(1-⟪y i,y j⟫_ℝ) := by
  have eq : d = e := by
    rcases lt_trichotomy d e with h|h|h
    · have b := (larger_independent hx ix hy hu hv hd h fit).fintype_card_le_finrank
      rw [Module.finrank_prod,Module.finrank_self] at b
      exact (dimy.not_ge b).elim
    · exact h
    have b := (larger_independent hy iy hx hv hu he h
      (fun i j => (fit i j).symm)).fintype_card_le_finrank
    rw [Module.finrank_prod,Module.finrank_self] at b
    exact (dimx.not_ge b).elim
  subst e
  refine ⟨rfl,fun i j => ?_⟩
  have g := (pow_left_inj₀ (base_pos hx hu i j).le (base_pos hy hv i j).le
    (show 2*d ≠ 0 by positivity)).mp (inv_inj.mp (fit i j))
  linarith

end
end Theory.ShellRigidity
