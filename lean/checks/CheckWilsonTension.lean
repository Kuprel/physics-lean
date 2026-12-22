import math.WilsonWeakTension

set_option autoImplicit false
open MeasureTheory Real Finset Theory.WilsonGaussian Theory.WilsonHarmonic Theory.WilsonScaleStep
open scoped InnerProductSpace

/-! The definitions behind the string tension bound at weak coupling, tests of the hypotheses of its
two main steps, and the final theorems for SU(n). -/

section
variable {X V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

example (b : ℝ) (w : X → ℝ) (K : X → X → ℝ) (Φ : X → V) (p : X × X) :
    weight b w K Φ p =
      w p.1 * w p.2 * exp (K p.1 p.2) * exp (-(b/2) * ‖Φ p.1 - Φ p.2‖^2) := rfl

example (b : ℝ) (Ψ : V → F) (u v : V) : noise b Ψ u v =
    ∫ n : V, exp (-(2*b) * ‖n‖^2) * ⟪Ψ (u + (2:ℝ) • n),Ψ (v + (2:ℝ) • n)⟫_ℝ := rfl

/-- Every linear map has the mean value property. -/
theorem linear_harmonic {b : ℝ} (hb : 0 < b) (L : V →L[ℝ] F) : Harmonic b L := by
  intro u
  have g := gauss (V := V) b hb
  have i : Integrable fun n : V => exp (-(2*b) * ‖n‖^2) • L (u + (2:ℝ) • n) := by
    refine shift_int (C := ‖L‖) (a := 1) (fun v => ?_) L.continuous (norm_nonneg _) one_pos.le hb u
    refine (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    linarith [add_one_le_exp (1 * ‖v‖)]
  have r : ∫ n : V, exp (-(2*b) * ‖n‖^2) • L (u + (2:ℝ) • n) =
      ∫ n : V, exp (-(2*b) * ‖n‖^2) • L (u - (2:ℝ) • n) := by
    rw [← integral_neg_eq_self]
    simp only [norm_neg,smul_neg,sub_eq_add_neg]
  have j : Integrable fun n : V => exp (-(2*b) * ‖n‖^2) • L (u - (2:ℝ) • n) := by
    simpa only [norm_neg,smul_neg,← sub_eq_add_neg] using i.comp_neg
  have s : (2:ℝ) • ∫ n : V, exp (-(2*b) * ‖n‖^2) • L (u + (2:ℝ) • n) =
      (2:ℝ) • (mass V b • L u) := by
    rw [two_smul]
    nth_rw 2 [r]
    rw [← integral_add i j,mass,← integral_smul_const,← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
    simp only [map_add,map_sub,map_smul]
    module
  exact smul_right_injective F (two_ne_zero (α := ℝ)) s

end

/-- The hypotheses on the loss can be met. -/
example : Loss (1/4) fun _ _ => 0 where
  pos := by norm_num
  left _ := monotone_const
  right _ := monotone_const
  linear _ _ := by simp
  one _ _ := by positivity
  split _ _ _ _ _ _ := by simp only [sqrt_zero,sum_const_zero,mul_zero,add_zero,zero_add]; positivity

/-! ## The final statement -/

namespace Final
open Filter Topology Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonStrongCoupling Theory.WilsonTension Theory.SpecialColour

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [MeasurableSpace G] (R : Colour G N) (P : Measure (Cell → G))

/-- The mean of a loop is the mean of the normalized real trace of the product of its links. -/
example (r T : ℕ) : mean R P r T = ∫ x, (R.ρ (path 0 0 T x * path 1 (0 + T • unit 0) r x *
    (path 0 (0 + r • unit 1) T x)⁻¹ * (path 1 0 r x)⁻¹)).trace.re / Fintype.card N ∂P := rfl

/-- A path is the product of n successive links. -/
example (a : Axis) (y : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    path a y 0 x = 1 ∧ path a y (n+1) x = path a y n x * x (y + n • unit a,a) := ⟨rfl,rfl⟩

example : tension R P = ⨅ p : ℕ × ℕ,
    -log (mean R P (p.1+1) (p.2+1)) / (((p.1+1 : ℕ):ℝ) * ((p.2+1 : ℕ):ℝ)) := rfl

/-- An infinite-volume limit: a limit point of the means over the periodic lattices. -/
example [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) :
    Limit R ν β P ↔ IsProbabilityMeasure P ∧ ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
      ∀ f : C(Cell → G,ℝ), Tendsto (fun n : ℕ => ∫ x, f x ∂torus R ν β (2*n+1)) l
        (𝓝 (∫ x, f x ∂P)) := ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

end

/-- **SU(n) in the defining representation.** At every β ≥ 4n² there is an infinite-volume limit.
In every such limit the rates of large loops converge to the string tension, which is at most
e^43 (n²/β)² exp(22 √(log(β/n²))). -/
theorem special (n : ℕ) [NeZero n] {β : ℝ} (hβ : 4*(n:ℝ)^2 ≤ β) :
    (∃ P : Measure (Cell → SU n), Limit (defining n) (haar n) β P) ∧
    ∀ P : Measure (Cell → SU n), Limit (defining n) (haar n) β P →
      Tendsto (fun p : ℕ × ℕ => -log (mean (defining n) P p.1 p.2) / (p.1*p.2))
        (atTop ×ˢ atTop) (𝓝 (tension (defining n) P)) ∧
      0 ≤ tension (defining n) P ∧
      tension (defining n) P ≤
        exp 43 * ((n:ℝ)^2/β)^2 * exp (22 * √(log (1/((n:ℝ)^2/β)))) := by
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have b0 : 0 < β := by nlinarith
  have small : 4 * ((Fintype.card (Fin n) : ℝ)^2/β) ≤ 1 := by
    rw [Fintype.card_fin,← mul_div_assoc,div_le_one b0]
    exact hβ
  refine ⟨exists_limit (defining n) (haar n) β,fun P h => ⟨h.rate_tendsto b0 small,
    tension_nonneg h b0.le,?_⟩⟩
  simpa only [Fintype.card_fin] using h.tension_le b0 small

end Final

#print axioms Theory.WilsonVacuum.Limit.any_loop
#print axioms Theory.WilsonVacuum.Limit.average_step
#print axioms Theory.WilsonVacuum.Limit.loss
#print axioms Theory.WilsonVacuum.Limit.mean_power
#print axioms Theory.WilsonVacuum.Limit.loops
#print axioms Theory.WilsonVacuum.Limit.rate_tendsto
#print axioms Theory.WilsonVacuum.Limit.tension_le
#print axioms Theory.WilsonVacuum.Limit.tension_power
#print axioms Final.special
#print axioms step
#print axioms linear_harmonic
#print axioms loss
#print axioms area
