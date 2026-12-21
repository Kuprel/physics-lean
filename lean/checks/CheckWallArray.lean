import checks.CheckWallSeedCriterion

/-!
# A family of wall observables in the transverse directions

A row sum bound on the entire array suffices. Each member can
be a different observable and the only support restriction is
that all fit in the same longitudinal patch.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences

variable {g : GaugeGroup} {l : ℕ+} {T W K N : ℕ} {a f : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {ε : ℝ}

variable {L H : ℕ} {B : ℝ} (D : Fin H → C(Configuration g l,ℂ))

def arrayBound (L : ℕ) (B : ℝ) :=
  ∀ i : Fin L, ∀ v, ∑ j : Fin L, ∑ u : Fin H, moment (wilsonLaw g l β ν)
    (copiesAt z (D v) i.val) (copiesAt z (D u) j.val) ≤ B

theorem copies_sum (j : ℕ) :
    copiesAt z (∑ v, D v) j = ∑ v, copiesAt z (D v) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [copiesAt,ih]
    apply ContinuousMap.ext
    intro U
    simp only [copiesAt,moved,ContinuousMap.comp_apply,ContinuousMap.sum_apply]

theorem array_wall (v : ∀ u, OnWalls T (D u)) : OnWalls T (∑ u, D u) := by
  intro U V h
  simp only [ContinuousMap.sum_apply,fun i => v i U V h]

theorem array_cost (h : l.val = 2*T) (v : ∀ u, OnWalls T (D u))
    (b : arrayBound ν β z D L B) :
    seedBound ν β z L (∑ u, D u) (H*B) := by
  intro i
  simp only [fun j => wall_rp ν β h (copies_wall z (array_wall D v) j)]
  simp only [copies_sum]
  have e (j : Fin L) : rp ν β (∑ u, copiesAt z (D u) j.val) (∑ u, copiesAt z (D u) i.val) =
      ∑ r, ∑ u, rp ν β (copiesAt z (D u) j.val) (copiesAt z (D r) i.val) := by
    rw [rp,reflect_swap ν l β]
    change rp ν β (∑ u, copiesAt z (D u) i.val) (∑ u, copiesAt z (D u) j.val) = _
    rw [rp_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [rp,reflect_swap ν l β]
    exact rp_sum ν β _ _
  simp_rw [e]
  rw [Finset.sum_comm]
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => b i r)
  simpa only [fun u j => wall_rp ν β h (copies_wall z (v u) j),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using q

omit [ν.IsHaarMeasure] in
theorem array_response (h : l.val = 2*T) (v : ∀ u, OnWalls T (D u))
    (f : C(Configuration g l,ℂ)) (L W : ℕ) :
    cross (sample ν β z f (∑ u, D u)) L W 0 =
      ∑ u, cross (sample ν β z f (D u)) L W 0 := by
  simp only [sample_eq ν β z h (array_wall D v),fun u => sample_eq ν β z h (v u),
    cross,rise,observe,copies_sum,rp_sum,Finset.sum_sub_distrib]

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.arrayBound
#print axioms WilsonPublicCheck.SideMirror.copies_sum
#print axioms WilsonPublicCheck.SideMirror.array_wall
#print axioms WilsonPublicCheck.SideMirror.array_cost
#print axioms WilsonPublicCheck.SideMirror.array_response
