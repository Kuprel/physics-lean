import FromAxioms.EntropyResolvent

/-!
# Complementary cuts and the energy of a purification

Write R and L for the two relative entropies. In a pure state their
difference is the vacuum modular generator expectation. The affine
commutation rule gives its change under translation. A purification
from the complementary cocycle preserves the state on the right and
dilates the left restrictions toward the cut by a factor r. We bound
its energy using the two one-sided resolvent tests, without requiring
a two-sided entropy derivative for the purified state.
-/
namespace FromAxioms.CutEntropy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure Param} {D C : ℝ → ℝ} {r : ℝ}

structure Purification (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Param) (D C : ℝ → ℝ) (r : ℝ) where
  ψ : ℝ → H
  v : H
  R : ℝ → ℝ
  L : ℝ → ℝ
  same : ∀ t, 0 ≤ t → R t = D t
  dilate : ∀ t, 0 ≤ t → L (-t) = C (-r*t)
  logR : ℝ → H
  logL : ℝ → H
  right : Resolvent μ ψ v (logR 0) R
  left : Resolvent μ (fun t => ψ (-t)) (-v) (logL 0) (fun t => L (-t))
  data : ∀ t, 0 ≤ t → L 0 ≤ L t
  expectR : ∀ t, R t = ⟪logR t,ψ t⟫
  expectL : ∀ t, L t = ⟪logL t,ψ t⟫
  G : ℝ → H
  complement : ∀ t, logL t - logR t = G t
  symmetric : ∀ t, ⟪G t,ψ 0⟫ = ⟪G 0,ψ t⟫
  U : ℝ → H ≃ₗᵢ[ℝ] H
  inverse : ∀ t, (U t).symm = U (-t)
  translate : ∀ t, ψ t = U t (ψ 0)
  P : H
  affine : ∀ t, G t = U t (G 0 + t • P)

namespace Purification
variable (A : Purification H μ D C r)

/-- E includes the modular factor 2π. -/
def energy := ⟪A.P,A.ψ 0⟫

theorem balance (t : ℝ) :
    A.L t - A.R t = A.L 0 - A.R 0 + t*A.energy := by
  rw [A.expectL,A.expectR,A.expectL 0,A.expectR 0,← inner_sub_left,← inner_sub_left,
    A.complement,A.complement,A.affine t,A.translate t,LinearIsometryEquiv.inner_map_map,
    inner_add_left,real_inner_smul_left]
  rfl

theorem commutator : 2*⟪A.G 0,A.v⟫ = A.energy := by
  have eq (t : ℝ) : ⟪A.G 0,A.ψ t⟫ =
      ⟪A.G 0,A.ψ (-t)⟫ + t*⟪A.P,A.ψ (-t)⟫ := by
    rw [← A.symmetric t,A.affine t,LinearIsometryEquiv.inner_map_eq_flip,A.inverse,
      ← A.translate,inner_add_left,real_inner_smul_left]
  have dr := (hasDerivAt_const (0:ℝ) (A.G 0)).inner ℝ A.right.smooth
  have dl := ((hasDerivAt_const (0:ℝ) (A.G 0)).inner ℝ A.left.smooth).add
    ((hasDerivAt_id' (0:ℝ)).mul ((hasDerivAt_const (0:ℝ) A.P).inner ℝ A.left.smooth))
  have h := dr.unique (dl.congr_of_eventuallyEq (Eventually.of_forall eq))
  simp [inner_neg_right] at h
  unfold energy
  linarith

theorem upper {d l : ℝ} (hd : HasDerivAt D d 0) (hl : HasDerivAt C l 0) :
    A.energy ≤ -d + r*l := by
  have hr := A.right.estimate hd.neg (by
    intro t ht
    simp only [Pi.neg_apply,A.same _ ht,A.same 0 le_rfl]
    ring)
  have hc : HasDerivAt (fun t => -C (-r*t)) (r*l) 0 := by
    have e : HasDerivAt C l (-r*0) := by simpa
    convert! (e.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul (-r))).neg using 1
    ring
  have hleft := A.left.estimate hc (by
    intro t ht
    rw [A.dilate t ht,A.dilate 0 le_rfl]
    ring)
  simp only [neg_zero,inner_neg_right] at hleft
  rw [← A.commutator,← A.complement,inner_sub_left]
  linarith

include A in
theorem secant (t : ℝ) (ht : 0 ≤ t) {d l : ℝ}
    (hd : HasDerivAt D d 0) (hl : HasDerivAt C l 0) :
    D 0 - D t ≤ t*(-d + r*l) := by
  have h := A.balance t
  rw [A.same t ht,A.same 0 le_rfl] at h
  linarith only [A.data t ht,h,mul_le_mul_of_nonneg_left (A.upper hd hl) ht]
end Purification

theorem support {d l : ℝ} (hd : HasDerivAt D d 0) (hl : HasDerivAt C l 0)
    (flow : ∀ᶠ r in 𝓝[>] (0:ℝ), Nonempty (Purification H μ D C r)) (t : ℝ) (ht : 0 ≤ t) :
    D 0 + t*d ≤ D t := by
  have lim : Tendsto (fun r => t*(-d+r*l)) (𝓝[>] 0) (𝓝 (t*(-d))) := by
    have he : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
    simpa using! ((he.mul_const l).const_add (-d)).const_mul t
  have le : D 0 - D t ≤ t*(-d) := ge_of_tendsto lim
    (flow.mono fun _ a => a.elim fun A => A.secant t ht hd hl)
  linarith
end
end FromAxioms.CutEntropy
