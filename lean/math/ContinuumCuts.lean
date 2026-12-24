import math.RegulatedCuts

/-!
# Regulated holographic entropy inequalities for measurable bulk regions

Only admissible regions and their Boolean combinations are required
to have a limiting area. The minimum is taken among regions with the
specified boundary trace, for each allowed boundary region, for example each finite union of
intervals. At any other region the entropy is only a lower bound for these areas. Boundary and bulk can be infinite.
-/
namespace Theory.HomologyCuts
open MeasureTheory Filter Topology
noncomputable section

structure Regulated (V B : Type*) [MeasurableSpace V] where
  boundary : B → V
  valid : (V → Bool) → Prop
  area : (V → Bool) → ℝ
  entropy : (B → Bool) → ℝ
  allowed : (B → Bool) → Prop
  minimum : ∀ R, allowed R → ∃ x, x ∘ boundary = R ∧ area x = entropy R ∧ valid x
  lower : ∀ x, valid x → entropy (x ∘ boundary) ≤ area x
  regroup : ∀ {x y z}, valid x → valid y → valid z → ∀ f, valid (f ∘ code x y z)
  meas : ∀ x, valid x → Measurable x
  pairs : ℕ → Measure (V × V)
  finite : ∀ n, IsFiniteMeasure (pairs n)
  limit : ∀ x, valid x → Tendsto (fun n => perimeter (pairs n) x) atTop (𝓝 (area x))

namespace Regulated
variable {V B : Type*} [MeasurableSpace V] (M : Regulated V B)

theorem interfaces {x y z : V → Bool} (hx : M.valid x) (hy : M.valid y) (hz : M.valid z) :
    ∃ w : Bits → Bits → ℝ, (∀ i j, 0 ≤ w i j) ∧
      ∀ f, M.area (f ∘ code x y z) = cost w f := by
  let _ := M.finite
  exact interfaces_of_limit M.pairs (code x y z)
    ((M.meas _ hx).prodMk ((M.meas _ hy).prodMk (M.meas _ hz))) _
    (fun f => M.limit _ (M.regroup hx hy hz f))

theorem strong_subadditivity {R S : B → Bool} (hR : M.allowed R) (hS : M.allowed S) :
    M.entropy (fun b => R b && S b) + M.entropy (fun b => R b || S b) ≤
      M.entropy R + M.entropy S := by
  obtain ⟨x,rfl,hx,vx⟩ := M.minimum R hR
  obtain ⟨y,rfl,hy,vy⟩ := M.minimum S hS
  let p := code x y y
  refine (add_le_add (M.lower (meet ∘ p) (M.regroup vx vy vy meet))
    (M.lower (join ∘ p) (M.regroup vx vy vy join))).trans ?_
  rw [← hx, ← hy]
  exact submodular_of_interfaces (M.interfaces vx vy vy)

theorem monogamy {A B' C : B → Bool} (ab : ∀ i, (A i && B' i) = false)
    (ac : ∀ i, (A i && C i) = false) (bc : ∀ i, (B' i && C i) = false)
    (h₁ : M.allowed fun b => A b || B' b) (h₂ : M.allowed fun b => A b || C b)
    (h₃ : M.allowed fun b => B' b || C b) :
    M.entropy A + M.entropy B' + M.entropy C + M.entropy (fun b => A b || B' b || C b) ≤
      M.entropy (fun b => A b || B' b) + M.entropy (fun b => A b || C b) +
        M.entropy (fun b => B' b || C b) :=
  monogamy_of_regrouping M.boundary M.entropy M.area M.valid M.allowed M.minimum
    (fun _ _ _ hx hy hz f => M.lower _ (M.regroup hx hy hz f))
    (fun _ _ _ hx hy hz => regroup_of_interfaces (M.interfaces hx hy hz)) ab ac bc h₁ h₂ h₃

end Regulated
end
end Theory.HomologyCuts
