import FromAxioms.RegulatedCuts

/-!
# Regulated holographic entropy inequalities for measurable bulk regions

Only admissible regions and their Boolean combinations are required
to have a limiting area. The minimum is taken among regions with the
specified boundary trace. The boundary and the bulk can both be infinite.
-/
namespace FromAxioms.HomologyCuts
open MeasureTheory Filter Topology
noncomputable section

structure Regulated (V B : Type*) [MeasurableSpace V] where
  boundary : B → V
  valid : (V → Bool) → Prop
  area : (V → Bool) → ℝ
  entropy : (B → Bool) → ℝ
  minimum : ∀ R, ∃ x, x ∘ boundary = R ∧ area x = entropy R ∧ valid x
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

theorem strong_subadditivity (R S : B → Bool) :
    M.entropy (fun b => R b && S b) + M.entropy (fun b => R b || S b) ≤
      M.entropy R + M.entropy S := by
  obtain ⟨x,rfl,hx,vx⟩ := M.minimum R
  obtain ⟨y,rfl,hy,vy⟩ := M.minimum S
  obtain ⟨w,hw,h⟩ := M.interfaces vx vy vy
  let p := code x y y
  refine (add_le_add (M.lower (meet ∘ p) (M.regroup vx vy vy meet))
    (M.lower (join ∘ p) (M.regroup vx vy vy join))).trans ?_
  rw [← hx, ← hy, h meet, h join, show M.area x = _ from h first,
    show M.area y = _ from h second]
  simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast ssa_bits i j) (hw i j)

theorem monogamy (A B' C : B → Bool)
    (ab : ∀ i, (A i && B' i) = false) (ac : ∀ i, (A i && C i) = false)
    (bc : ∀ i, (B' i && C i) = false) :
    M.entropy A + M.entropy B' + M.entropy C + M.entropy (fun b => A b || B' b || C b) ≤
      M.entropy (fun b => A b || B' b) + M.entropy (fun b => A b || C b) +
        M.entropy (fun b => B' b || C b) := by
  obtain ⟨x,hxb,hx,vx⟩ := M.minimum (fun b => A b || B' b)
  obtain ⟨y,hyb,hy,vy⟩ := M.minimum (fun b => A b || C b)
  obtain ⟨z,hzb,hz,vz⟩ := M.minimum (fun b => B' b || C b)
  obtain ⟨w,hw,h⟩ := M.interfaces vx vy vz
  let p := code x y z
  have atBoundary (i : B) : aOnly (p (M.boundary i)) = A i ∧ bOnly (p (M.boundary i)) = B' i ∧
      cOnly (p (M.boundary i)) = C i ∧ union3 (p (M.boundary i)) = (A i || B' i || C i) := by
    have e : p (M.boundary i) = (A i || B' i, A i || C i, B' i || C i) :=
      Prod.ext (congrFun hxb i) (Prod.ext (congrFun hyb i) (congrFun hzb i))
    rw [e]
    exact labels _ _ _ (ab i) (ac i) (bc i)
  have bnd := add_le_add (add_le_add (add_le_add (M.lower (aOnly ∘ p) (M.regroup vx vy vz aOnly))
    (M.lower (bOnly ∘ p) (M.regroup vx vy vz bOnly)))
    (M.lower (cOnly ∘ p) (M.regroup vx vy vz cOnly)))
    (M.lower (union3 ∘ p) (M.regroup vx vy vz union3))
  rw [show (aOnly ∘ p) ∘ M.boundary = A from funext fun i => (atBoundary i).1,
    show (bOnly ∘ p) ∘ M.boundary = B' from funext fun i => (atBoundary i).2.1,
    show (cOnly ∘ p) ∘ M.boundary = C from funext fun i => (atBoundary i).2.2.1,
    show (union3 ∘ p) ∘ M.boundary = (fun i => A i || B' i || C i) from
      funext fun i => (atBoundary i).2.2.2] at bnd
  refine bnd.trans ?_
  rw [← hx, ← hy, ← hz, h aOnly, h bOnly, h cOnly, h union3,
    show M.area x = _ from h first, show M.area y = _ from h second,
    show M.area z = _ from h third]
  simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast mmi_bits i j) (hw i j)

end Regulated
end
end FromAxioms.HomologyCuts
