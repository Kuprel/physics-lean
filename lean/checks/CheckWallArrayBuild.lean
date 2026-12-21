import checks.CheckWallArray

/-!
# Building one successful row from an array

An individual observable only needs a response at the scale
of the square root of the energy excess per array entry.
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

variable {L H w R : ℕ} {A B Y α : ℝ}

theorem array_seed (h : l.val = 2*T) (D : Fin H → C(Configuration g l,ℂ))
    (v : ∀ u, OnWalls T (D u)) (b : arrayBound ν β z D L B)
    (p : 0 < H) (q : 0 < B) (r : 0 ≤ A)
    (a : ∀ u, A ≤ cross (sample ν β z f (D u)) L W 0)
    (cost : Y*B ≤ L*H*A^2) :
    seedTrial ν β z L W Y f (∑ u, D u) := by
  refine ⟨H*B,by positivity,array_cost ν β z D h v b,?_⟩
  rw [array_response ν β z D h v]
  have m := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => a i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) m 2) (by positivity : (0:ℝ) ≤ L))
  linarith only [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) H)]

theorem transverse_seed (h : l.val = 2*T) (σ : Equiv.Perm Axis) (y : Site l)
    (D : Fin (L^2) → C(Configuration g l,ℂ)) (u : ∀ i, Reads (patch σ y (w*R) T) (D i))
    (b : arrayBound ν β z (fun i => (D i).comp (frame σ g y)) L B)
    (p : 0 < L) (q : 0 < B) (r : 0 < α) (t : 0 < Y)
    (a : ∀ i, α * Real.sqrt (Y / (L:ℝ)^3) ≤
      cross (sample ν β z f ((D i).comp (frame σ g y))) L W 0) :
    ∃ c, Reads (patch σ y (w*R) T) c ∧ seedTrial ν β z L W (α^2/B*Y) f
      (c.comp (frame σ g y)) := by
  refine ⟨∑ i, D i,?_,?_⟩
  · intro U V j
    simp only [ContinuousMap.sum_apply,fun i => u i U V j]
  rw [show (∑ i, D i).comp (frame σ g y) = ∑ i, (D i).comp (frame σ g y) from
    ContinuousMap.ext (fun U => by simp only [ContinuousMap.comp_apply,ContinuousMap.sum_apply])]
  apply array_seed ν β z h _ (fun i => ((patch_mem _ _).mp (u i)).2) b
    (by positivity) q (by positivity) a
  rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_pow]
  apply le_of_eq
  field_simp

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.array_seed
#print axioms WilsonPublicCheck.SideMirror.transverse_seed
