import math.WeightedReachability
import math.OperationalFaces

/-!
# From the normalized omission experiment to a weighted face

The omission condition fixes the zero set on normalized states. Normalization then
determines the embedding on the entire cone and even its span. The
omitted outcome must be observable somewhere for the face to be
proper. For disagreement of a pair this follows from the two opposite
single-bit preparations.
-/
namespace Theory.WeightedOmission
noncomputable section
open Set StateCount Apart ModelOperations WeightedReachability

variable {A B : StateCount.System} {u : Weight A} {v : Weight B}
  {L : Operations A.Space} {R : Operations B.Space}
  {p : Module.Dual ℝ B.Space} {j : A.Space →ₗ[ℝ] B.Space}
  (small : L.states = base u) (large : R.states = base v)

include small large

omit small in
theorem nonnegative (test : p ∈ R.effects) (y : B.Space) (hy : y ∈ B.cone) :
    0 ≤ p y := by
  by_cases h : y = 0
  · rw [h,map_zero]
  obtain ⟨b,hb,eq⟩ := normalize v hy h
  rw [eq,map_smul,smul_eq_mul]
  exact mul_nonneg (v.pos _ hy h).le (R.valid _ test (large.symm.subset hb)).1

omit small large

section Pair
open PairTables
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S : Set X} (C : WeightedChart A S) (T : LocalTables A A B)
  (e : X →ᵃ[ℝ] ℝ) (a : X)

local notation "sure" => (AffineMap.const ℝ X (1:ℝ))

/-- Opposite deterministic inputs give an observable disagreement. -/
theorem possible (ha : a ∈ S) (yes : e a = 1) (no : ∃ b ∈ S, e b = 0)
    (reads : ∀ z, p z = pairOdds C T z e (sure - e) + pairOdds C T z (sure - e) e) :
    ∃ z ∈ B.cone, 0 < p z := by
  have prep (x) (hx : x ∈ S) : ∃ u ∈ A.cone, C.coords u = (1,x) :=
    C.image.symm.subset ⟨1,zero_le_one,x,hx,(one_smul _ _).symm⟩
  obtain ⟨b,hb,hno⟩ := no
  obtain ⟨x,hx,cx⟩ := prep a ha
  obtain ⟨y,hy,cy⟩ := prep b hb
  obtain ⟨z,hz,h⟩ := T.prepare x hx y hy
  refine ⟨z,hz,?_⟩
  rw [reads,pairOdds_product C T cx cy h,pairOdds_product C T cx cy h]
  simp [yes,hno]
end Pair
end
end Theory.WeightedOmission
