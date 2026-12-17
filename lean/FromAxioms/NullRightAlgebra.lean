import FromAxioms.NullRaySpace
import FromAxioms.NullModularProbe
import FromAxioms.CutStateInvariance

/-!
# Right algebra of the regulated fields

At a point strictly to the right of the displaced cut the shifted
Gaussian smearing is in the closed real subspace. Hence each regulated
Weyl operator, and a product of two such operators, belongs to the
right algebra once its transverse disk stays on one side of the rim.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open RelativeGraph

variable {C : Cut} {x y : Space C} {m t b : ℝ} {B : Region}

theorem probe_shift (C D : Cut) (ℏ : ℝ) (z : ℂ) (w a b : ℝ) (n : ℕ)
    (h : ∀ p ∈ window z n, D.height p = C.height p + b) :
    probe C ℏ z w a n = probe D ℏ z (w-b) a n := by
  classical
  apply Lp.ext
  filter_upwards [probe_ae C ℏ z w a n,probe_ae D ℏ z (w-b) a n] with p i j
  rw [i,j]
  by_cases k : p.2 ∈ window z n
  · rw [if_pos k,if_pos k,h _ k,show C.height p.2 + b + (w-b) = C.height p.2 + w by ring]
  rw [if_neg k,if_neg k]

theorem probe_mem (D : Cut) (ℏ : ℝ) (z : ℂ) (a r : ℝ) (n : ℕ)
    {w : ℝ} (hw : 0 ≤ w) :
    ((I*r) • probe D ℏ z w a n) ∈ D.space := by
  rw [probe,← map_smul,Cut.mem,← map_smul]
  apply along_mem _ hw
  have e : (I*r) * (-I*κ ℏ) = (↑(r*κ ℏ) : ℂ) := by
    rw [ofReal_mul]
    linear_combination -((r:ℂ) * κ ℏ) * I_sq
  rw [smul_smul,e,coe_smul]
  exact base.smul_mem _ (ray_mem a n z)

theorem field_mem (B : Region) (C : Cut) (m t ℏ : ℝ) (z : ℂ) (a r : ℝ) (n : ℕ)
    (h : ∀ p ∈ window z n, (B.moveBy C t).height p = C.height p + b)
    {w : ℝ} (hw : b < w) :
    field C (probe C ℏ z w a n) r ∈ ((B.split C m).left t).commutant := by
  rw [field,probe_shift C _ ℏ z w a b n h]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro T hT
  exact ((B.geometric C m t T).mp hT _ (probe_mem _ _ _ _ _ _ (sub_nonneg.mpr hw.le))).symm

theorem expectation {M : VonNeumannAlgebra (Space C)} (h : Same M x y)
    {T : Space C →L[ℂ] Space C} (ht : T ∈ M) : ⟪x,T x⟫_ℂ = ⟪y,T y⟫_ℂ := by
  have add (c : ℂ) : ‖x + c • T x‖ = ‖y + c • T y‖ :=
    h (1 + c • T) (M.add_mem M.one_mem (M.smul_mem ht c))
  have sub (c : ℂ) : ‖x - c • T x‖ = ‖y - c • T y‖ :=
    h (1 - c • T) (M.sub_mem M.one_mem (M.smul_mem ht c))
  have plus : ‖x + T x‖ = ‖y + T y‖ := by simpa using add 1
  have minus : ‖x - T x‖ = ‖y - T y‖ := by simpa using sub 1
  rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four,plus,minus,add,sub]

theorem regulated_same (h : Same ((B.split C m).left t).commutant x y) (ℏ : ℝ)
    (z : ℂ) (a : ℝ) (n : ℕ)
    (k : ∀ p ∈ window z n, (B.moveBy C t).height p = C.height p + b)
    {w u : ℝ} (hw : b < w) (hu : b < u) :
    regulated x ℏ z w u a n = regulated y ℏ z w u a n := by
  let P := field C (probe C ℏ z w 0 n)
  let Q := field C (probe C ℏ z u a n)
  have e : characteristic x P Q = characteristic y P Q := by
    funext r s
    have v : product P Q r s x x = product P Q r s y y :=
      expectation h (T:=P r * Q s) (mul_mem (field_mem B C m t ℏ z 0 r n k hw)
        (field_mem B C m t ℏ z a s n k hu))
    rw [characteristic,characteristic,v]
  change normal x P Q = normal y P Q
  rw [normal,normal,e]

/-- The local stress at an interior affine point is also determined
by this restriction. Only a neighborhood of that point is needed. -/
theorem same_stress (h : Same ((B.split C m).left t).commutant x y)
    (ℏ : ℝ) (z : ℂ)
    (k : ∀ᶠ n in atTop, ∀ p ∈ window z n, (B.moveBy C t).height p = C.height p + b)
    {u : ℝ} (hu : b < u) : stress x ℏ u z = stress y ℏ u z := by
  unfold stress
  apply EventuallyEq.deriv_eq
  filter_upwards [lt_mem_nhds hu] with v hv
  unfold first
  apply EventuallyEq.deriv_eq
  filter_upwards [lt_mem_nhds hu] with w hw
  unfold covariance limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [k] with n hn
  exact regulated_same h ℏ z 0 n hn hw hv

theorem same_generator (h : Same ((B.split C m).left t).commutant x y)
    (ℏ : ℝ) (z : ℂ)
    (k : ∀ᶠ n in atTop, ∀ p ∈ window z n, (B.moveBy C t).height p = C.height p + b)
    {u : ℝ} (hu : b < u) :
    generator x B ℏ m t u z = generator y B ℏ m t u z := by
  have e : orbit x B ℏ m t z u = orbit y B ℏ m t z u := by
    funext s
    unfold orbit
    apply EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds hu] with w hw
    have j : b < zoom b u s := lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) (sub_pos.mpr hu))
    unfold limUnder
    apply congrArg Filter.lim
    apply Filter.map_congr
    filter_upwards [k,mixed_eq x B ℏ m t b z k w u s,mixed_eq y B ℏ m t b z k w u s]
      with n hn i l
    exact i.trans ((regulated_same h ℏ z (π*s) n hn hw j).trans l.symm)
  rw [generator,generator,e]

end
end FromAxioms.NullStress
