import math.HermiteBasis

/-!
# Weighted shifts on the complete Hermite basis
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

open SchrodingerMath
variable {a : ℝ} (ha : 0 < a)

theorem ladder_weight (n : ℕ) : ∃ c : ℂ,
    j (raise a (unitTest ha n)) = c • basis ha (n+1) ∧
    j (lower a (unitTest ha (n+1))) = conj c • basis ha n := by
  have hr : ∃ c : ℂ, j (raise a (unitTest ha n)) = c • basis ha (n+1) := by
    rw [unitTest,map_smul,step,map_smul]
    change ∃ c : ℂ, _ • vector ha (n+1) = _
    rw [vector_eq ha (n+1),smul_smul]
    exact ⟨_,rfl⟩
  have hl : ∃ d : ℂ, j (lower a (unitTest ha (n+1))) = d • basis ha n := by
    rw [unitTest,map_smul,low_succ,map_smul,map_smul]
    change ∃ d : ℂ, _ • _ • vector ha n = _
    rw [vector_eq ha n,smul_smul,smul_smul]
    exact ⟨_,rfl⟩
  obtain ⟨c,hc⟩ := hr
  obtain ⟨d,hd⟩ := hl
  have e := adjoint a (unitTest ha n) (unitTest ha (n+1))
  rw [hc,hd,← basis_apply,← basis_apply,inner_smul_left,inner_smul_right,
    orthonormal_iff_ite.mp (basis ha).orthonormal,
    orthonormal_iff_ite.mp (basis ha).orthonormal] at e
  simp only [ite_true,mul_one] at e
  exact ⟨c,hc,e.symm ▸ hd⟩

theorem unit_low : j (lower a (unitTest ha 0)) = 0 := by
  rw [unitTest,map_smul,low_zero,smul_zero,map_zero]

theorem shift_up (φ : S) (f : H) (n : ℕ) :
    ⟪j (raise a φ),basis ha (n+1)⟫_ℂ * ⟪basis ha (n+1),f⟫_ℂ =
    ⟪j φ,basis ha n⟫_ℂ * ⟪j (raise a (unitTest ha n)),f⟫_ℂ := by
  obtain ⟨c,hr,hl⟩ := ladder_weight ha n
  nth_rw 1 [basis_apply]
  rw [adjoint,hl,hr,inner_smul_right,inner_smul_left,mul_assoc,mul_left_comm]

theorem shift_down (φ : S) (f : H) (n : ℕ) :
    ⟪j (lower a φ),basis ha n⟫_ℂ * ⟪basis ha n,f⟫_ℂ =
    ⟪j φ,basis ha (n+1)⟫_ℂ * ⟪j (lower a (unitTest ha (n+1))),f⟫_ℂ := by
  obtain ⟨c,hr,hl⟩ := ladder_weight ha n
  nth_rw 1 [basis_apply]
  rw [adjoint',hl,hr,inner_smul_right,inner_smul_left,starRingEnd_self_apply,mul_assoc,mul_left_comm]


/-- It is enough to test the weak raising or lowering relation on the
Hermite basis. Parseval moves the unbounded operator to the other side
of the pairing with a one-index shift. -/
theorem test_raise {f g : H} (h : ∀ n, ⟪j (raise a (unitTest ha n)),f⟫_ℂ =
    ⟪basis ha n,g⟫_ℂ) (φ : S) : ⟪j (raise a φ),f⟫_ℂ = ⟪j φ,g⟫_ℂ := by
  have hz : ⟪j (raise a φ),basis ha 0⟫_ℂ = 0 := by
    rw [basis_apply,adjoint,unit_low,inner_zero_right]
  rw [← (basis ha).tsum_inner_mul_inner (j (raise a φ)) f,
    ((basis ha).hasSum_inner_mul_inner _ _).summable.tsum_eq_zero_add,
    hz,zero_mul,zero_add,← (basis ha).tsum_inner_mul_inner (j φ) g]
  exact tsum_congr fun n => (shift_up ha φ f n).trans (by rw [h])

theorem test_lower {f g : H} (h : ∀ n, ⟪j (lower a (unitTest ha n)),f⟫_ℂ =
    ⟪basis ha n,g⟫_ℂ) (φ : S) : ⟪j (lower a φ),f⟫_ℂ = ⟪j φ,g⟫_ℂ := by
  have hz : ⟪basis ha 0,g⟫_ℂ = 0 := by rw [← h,unit_low,inner_zero_left]
  rw [← (basis ha).tsum_inner_mul_inner (j φ) g,
    ((basis ha).hasSum_inner_mul_inner _ _).summable.tsum_eq_zero_add,
    hz,mul_zero,zero_add,← (basis ha).tsum_inner_mul_inner (j (lower a φ)) f]
  exact tsum_congr fun n => (shift_down ha φ f n).trans (by rw [h])

def rot (w t : ℝ) := Multiplier.phase w t

theorem gap (w t : ℝ) (n : ℕ) :
    Multiplier.phase (energy 1 w (n+1)) t = rot w t * Multiplier.phase (energy 1 w n) t := by
  rw [rot,Multiplier.phase,Multiplier.phase,Multiplier.phase,← exp_add]
  unfold energy
  push_cast
  ring_nf

theorem gap_inv (w t : ℝ) (n : ℕ) :
    Multiplier.phase (energy 1 w n) t = rot w (-t) * Multiplier.phase (energy 1 w (n+1)) t := by
  rw [gap,← mul_assoc,rot,rot,← Multiplier.phase_add,neg_add_cancel]
  simp [Multiplier.phase]



variable {f g : H} (w t : ℝ)

theorem rotate_up (h : ∀ φ : S, ⟪j (raise a φ),f⟫_ℂ = ⟪j φ,g⟫_ℂ) (φ : S) :
    ⟪j (raise a φ),(evolution ha w).U t f⟫_ℂ =
    ⟪j φ,rot w t • (evolution ha w).U t g⟫_ℂ := by
  apply test_raise ha
  intro n
  have e := h (unitTest ha n)
  obtain ⟨c,hc,_⟩ := ladder_weight ha n
  rw [hc,← basis_apply,inner_smul_left] at e
  rw [hc,inner_smul_left,inner_smul_right,evolution,diagonal,DiscreteEvolution.evolution,
    DiscreteEvolution.evolution,gap,← e]
  ring

theorem rotate_down (h : ∀ φ : S, ⟪j (lower a φ),f⟫_ℂ = ⟪j φ,g⟫_ℂ) (φ : S) :
    ⟪j (lower a φ),(evolution ha w).U t f⟫_ℂ =
    ⟪j φ,rot w (-t) • (evolution ha w).U t g⟫_ℂ := by
  apply test_lower ha
  intro n
  cases n with
  | zero =>
    have e := h (unitTest ha 0)
    rw [unit_low,inner_zero_left,← basis_apply] at e
    rw [unit_low,inner_zero_left,inner_smul_right,evolution,diagonal,
      DiscreteEvolution.evolution,← e,mul_zero,mul_zero]
  | succ n =>
    have e := h (unitTest ha (n+1))
    obtain ⟨c,_,hc⟩ := ladder_weight ha n
    rw [hc,← basis_apply,inner_smul_left] at e
    rw [hc,inner_smul_left,inner_smul_right,evolution,diagonal,DiscreteEvolution.evolution,
      DiscreteEvolution.evolution,gap_inv w t n,← e]
    ring



end
end Theory.Oscillator
