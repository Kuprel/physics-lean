import math.ChargeConvex

/-!
# No loss of exponent when passing from a continuous mixture to any one phase
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

open MassLaplace LaplaceTests

variable {F : ℝ → ℝ} {m B : ℝ} {f : X → ℝ → ℝ}

theorem on_phases (c : ∀ t > 0, Continuous fun x => f x t) (p : ∀ x, Positive (f x))
    (e : ∀ t > 0, (∫ x, f x t ∂μ) = F t) (b : ∀ᶠ n in atTop, scaledDrop m F n ≤ B)
    (x : X) : Antitone (scaledDrop m (f x)) := by
  refine component (μ:=μ) (C:=B) (f:=fun y => scaledDrop m (f y))
    (fun _ => continuous_const.mul ((c _ (by positivity)).sub (c _ (by positivity))))
    (fun y => scaled_nonneg (p y) m) (fun y => scaled_convex (p y) m) ?_ x
  filter_upwards [b] with n k
  have i (t : ℝ) (u : 0 < t) : Integrable (fun y => f y t) μ :=
    (c t u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [scaledDrop,defect,observations]
  rw [integral_const_mul,integral_sub (i _ (by positivity)) (i _ (by positivity)),
    e _ (by positivity),e _ (by positivity)]
  exact k

theorem bounded_gap {ν : Measure ℝ} (r : Represents F ν)
    (b : ∃ᶠ n in atTop, scaledDrop m F n ≤ B) : ν (Ioo 0 m) = 0 := by
  have h := regular_of_repr r
  have s := supported.mpr r.support
  have e := defect_gap (η:=m) (C:=B) h s
  rw [zero_add,plain r] at e
  exact e b

theorem scaled_limit {ν : Measure ℝ} (r : Represents F ν) (d : ν (Ioo 0 m) = 0) :
    Antitone (scaledDrop m F) := by
  apply antitone_nat_of_succ_le
  intro n
  apply sub_nonpos.mp
  rw [scaledDrop,defect_step]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le)
    ((cools_iff _ _ _).mp (cools_all r d n))

end
end Theory.ChargeDecay
