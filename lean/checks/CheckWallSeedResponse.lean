import checks.CheckWallSeedCost

/-!
# The response of a translated row

The gradient overlap telescopes. Comparing the row with a
translate by W gives a mixed second difference of the four
ordinary readings at 0, L, W and W+L.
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

theorem move_collected (a : C(Configuration g l,ℂ)) (L j : ℕ) :
    copiesAt z (collect z L a) j = ∑ i : Fin L, copiesAt z a (i.val+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [copiesAt,ih]
    apply ContinuousMap.ext
    intro U
    simp only [copiesAt,moved,ContinuousMap.comp_apply,ContinuousMap.sum_apply]
    rfl

omit [ν.IsHaarMeasure] in
theorem shifted_collected (a f : C(Configuration g l,ℂ)) (L j : ℕ) :
    rp ν β (copiesAt z (collect z L a) j) f =
      ∑ i ∈ Finset.range L, rp ν β (copiesAt z a (j+i)) f := by
  rw [move_collected,rp_sum,← Fin.sum_univ_eq_sum_range]
  simp only [add_comm j]

theorem row_observe (a f : C(Configuration g l,ℂ)) (L j : ℕ) :
    rp ν β (copiesAt z (collect z L a) j) (gradient f z) =
      rise (observe ν β z f a) L j := by
  rw [shifted_collected]
  simp_rw [← rise_reading]
  simpa using WallDifferences.total (observe ν β z f a) 1 L j

theorem row_cross (h : l.val = 2*T) (u : OnWalls T a)
    (f : C(Configuration g l,ℂ)) (L W : ℕ) :
    cross (observe ν β z f (collect z L a)) 1 W 0 =
      cross (sample ν β z f a) L W 0 := by
  rw [sample_eq ν β z h u,cross,cross,rise_reading,rise_reading,row_observe,row_observe]

variable {w R L : ℕ} (σ : Equiv.Perm Axis) (y : Site l)

theorem assemble (e : z.val = sites σ l (jump l R))
    (u : InSlab (L*R) a) (v : OnWalls T (a.comp (frame σ g y)))
    (p : L ≤ w) (sm : 2*(w*R) < l.val) :
    ∃ c, Reads (patch σ y (w*R) T) c ∧
      c.comp (frame σ g y) = collect z L (a.comp (frame σ g y)) := by
  let c := ∑ i : Fin L, later (i.val*R) a
  have f : c.comp (frame σ g y) = collect z L (a.comp (frame σ g y)) := by
    apply ContinuousMap.ext
    intro U
    simp only [collect,c,ContinuousMap.comp_apply,ContinuousMap.sum_apply,moved_copies σ y z e]
  refine ⟨c,(patch_mem σ y).mpr ⟨?_,f.symm ▸ collected_wall z v L⟩,f⟩
  have a₁ : L*R ≤ w*R := Nat.mul_le_mul_right _ p
  have s (i : Fin L) : InSlab (2*(w*R)) (later (i.val*R) a) := by
    have a₂ := Nat.mul_le_mul_right R i.isLt.le
    exact Rectangle.later_in sm (by omega) u
  intro U V t
  simp only [c,ContinuousMap.sum_apply,fun i => s i U V t]

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.move_collected
#print axioms WilsonPublicCheck.SideMirror.shifted_collected
#print axioms WilsonPublicCheck.SideMirror.row_observe
#print axioms WilsonPublicCheck.SideMirror.row_cross
#print axioms WilsonPublicCheck.SideMirror.assemble
