import math.AdSCylinderHolonomy

/-!
# Oriented chiral traces determine the BTZ charges
-/
namespace Theory.AdSCylinder
open Theory.AdSBoundary Theory.AdSGravity Theory.BTZQuotient Real
open scoped ContDiff Topology Matrix.Norms.Operator
noncomputable section

open Matrix
open AdSGlobal (SL action)

def tr (X : SL) := X.val.trace

theorem tr_conj (g X : SL) : tr (g*X*g⁻¹) = tr X := by
  change (g.val * X.val * (g⁻¹).val).trace = _
  rw [Matrix.trace_mul_cycle,
    show (g⁻¹).val * g.val = 1 from congrArg Subtype.val (inv_mul_cancel g),Matrix.one_mul]
  rfl

theorem tr_negative (X : SL) : tr (-X) = -tr X :=
  Matrix.trace_neg _

theorem tr_hill (k : ℝ) : tr (step (k^2) (2*π)) = 2*cosh (k*(2*π)) := by
  rw [tr,hyperbolic]
  simp [Matrix.trace,Fin.sum_univ_two,block,two_mul]

theorem tr_pos {a : ℝ} (ha : 0 ≤ a) : 0 < tr (step a (2*π)) := by
  rw [← sq_sqrt ha,tr_hill]
  positivity

theorem tr_strict {a : ℝ} (ha : 0 < a) : 2 < tr (step a (2*π)) := by
  rw [← sq_sqrt ha.le,tr_hill]
  linarith [one_lt_cosh.mpr (show √a*(2*π) ≠ 0 by positivity)]

theorem tr_zero : tr (step 0 (2*π)) = 2 := by simpa using tr_hill 0

theorem tr_injective {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : tr (step a (2*π)) = tr (step b (2*π))) : a = b := by
  rw [← sq_sqrt ha,← sq_sqrt hb,tr_hill,tr_hill] at e
  have q := cosh_strictMonoOn.injOn (x₁ := √a*(2*π)) (x₂ := √b*(2*π))
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e)
  have r := mul_right_cancel₀ (by positivity : 2*π ≠ 0) q
  rw [← sq_sqrt ha,r,sq_sqrt hb]

/-- The simultaneous central sign is resolved by positivity of the first
trace on the BTZ branch, including the parabolic endpoint. -/
theorem lift_unique (U V : SL × SL) (hu : 0 < tr U.1) (hv : 0 < tr V.1)
    (h : action SL U = action SL V) : U = V := by
  have e : U⁻¹ * V ∈ (action SL).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  rcases (AdSGlobal.global_kernel _).mp e with a|a
  · exact inv_mul_eq_one.mp a
  · have z := inv_mul_eq_iff_eq_mul.mp a
    have z₁ : V.1 = -U.1 := by
      rw [z,Prod.fst_mul]
      change U.1 * (-1) = -U.1
      exact mul_neg_one _
    rw [z₁,tr_negative] at hv
    linarith

theorem rates_of_conjugacy {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (g : SL × SL)
    (e : action SL g * holonomy a b * (action SL g)⁻¹ = holonomy c d) : a = c ∧ b = d := by
  have r : action SL (g * pair a b * g⁻¹) = action SL (pair c d) := by
    rw [map_mul,map_mul,map_inv]
    exact e
  have h : 0 < tr (g * pair a b * g⁻¹).1 := by
    change 0 < tr (g.1*step a (2*π)*g.1⁻¹)
    rw [tr_conj]
    exact tr_pos ha
  have z := lift_unique _ _ h (tr_pos hc) r
  have z₁ : g.1 * step a (2*π) * g.1⁻¹ = step c (2*π) := congrArg Prod.fst z
  have z₂ : g.2 * step b (2*π) * g.2⁻¹ = step d (2*π) := congrArg Prod.snd z
  exact ⟨tr_injective ha hc ((tr_conj _ _).symm.trans (congrArg tr z₁)),
    tr_injective hb hd ((tr_conj _ _).symm.trans (congrArg tr z₂))⟩

/-- At fixed scales and with the two chiralities ordered, changing the
developing frame preserves the mass and the signed spin. -/
theorem recover {L G M J M' J' : ℝ} (hL : 0 < L) (hG : 0 < G)
    (h : |J| ≤ M*L) (h' : |J'| ≤ M'*L) (g : SL × SL)
    (e : action SL g * holonomy (left L G M J) (right L G M J) * (action SL g)⁻¹ =
      holonomy (left L G M' J') (right L G M' J')) : M = M' ∧ J = J' := by
  obtain ⟨ha,hb⟩ := (real_rates hL hG).mp h
  obtain ⟨hc,hd⟩ := (real_rates hL hG).mp h'
  obtain ⟨u,v⟩ := rates_of_conjugacy ha hb hc hd g e
  unfold left at u
  unfold right at v
  constructor
  · apply mul_left_cancel₀ (show 4*G ≠ 0 by positivity)
    linarith
  · field_simp at u v
    linarith

end
end Theory.AdSCylinder
