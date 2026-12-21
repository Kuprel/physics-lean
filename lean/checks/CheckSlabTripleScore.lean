import checks.CheckSlabTriple
import checks.CheckWallStepComparison
import math.SlabDifference

/-!
# A three-point inequality forced by one high odd score

The shifts may be chosen before the placement of the detector.
First recenter it in the prescribed slab, then compare the three
translated pairings with the target pairings.
-/
namespace WilsonPublicCheck.SlabReflection
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open SideMirror SlabDifference

variable {g : GaugeGroup} {l : ℕ+} {T w L R H : ℕ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (σ : Equiv.Perm Axis) (y : Site l) (z : Offset l)
  {f : C(Configuration g l,ℂ)} {r η : ℝ}

theorem force_triple (e : z.val = sites σ l (jump l R)) (k : l.val = 2*T)
    (u : InSlab T f) (h : w ≤ L) (v : (2*L+H)*R ≤ T)
    (a : 0 < η) (c : η ≤ 1) (b : 0 ≤ r) (t : 0 < rp ν β f f)
    (q : (1-η^2)*rp ν β f f ≤ oddScore ν β (w*R) σ y T f) :
    let m := fun j => rp ν β f (copiesAt z f j) / rp ν β f f
    WallGradient.form r (m (2*L)) (m (2*L+H)) (m (2*L+(H+H))) ≤ 4*(r+1)^2*η := by
  have p : 2*(L*R) < l.val := by
    have := half_positive k
    rw [Nat.add_mul,Nat.mul_assoc] at v
    omega
  obtain ⟨x,i⟩ := score_increases σ y ν β (T:=T) p (Nat.mul_le_mul_right R h) f
  obtain ⟨d,j,o,m⟩ := (block_best ν β (L*R) σ x T f).1
  have g₀ := (q.trans i).trans_eq m.symm
  obtain ⟨g₁,g₂⟩ := high_score ν β k u o a c g₀
  have err := correlate ν β z k u (in_half o) a g₁ (by linarith only [t]) g₂
  exact WallGradient.normalize b t (err _) (err _) (err _)
    (odd_triple ν β σ x z e k j v o r)

theorem force_reading (e : z.val = sites σ l (jump l R)) (k : l.val = 2*T)
    (u : InSlab T f) (h : w ≤ L) (l₀ : 0 < L) (v : (2*L+H)*R ≤ T)
    (a : 0 < η) (c : η ≤ 1) (b : 0 ≤ r) (t : 0 < 2*tableLoss ν β z f 1)
    (q : (1-η^2)*(2*tableLoss ν β z f 1) ≤ oddScore ν β (w*R) σ y T (gradient f z)) :
    let m := WallGradient.unitValue (tableLoss ν β z f) (2*tableLoss ν β z f 1)
    WallGradient.form r (m (2*L)) (m (2*L+H)) (m (2*L+(H+H))) ≤ 4*(r+1)^2*η := by
  rw [← read_size] at t q
  have f₀ := force_triple (f:=gradient f z) ν β σ y z e k (u.sub (half_move z u))
    h v a c b t q
  dsimp only at f₀
  rwa [read_unit ν β z f (show 0 < 2*L by omega),
    read_unit ν β z f (show 0 < 2*L+H by omega),
    read_unit ν β z f (show 0 < 2*L+(H+H) by omega),read_size] at f₀

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.force_triple
#print axioms WilsonPublicCheck.SlabReflection.force_reading
