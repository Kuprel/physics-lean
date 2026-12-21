import checks.CheckWallDrop
import checks.CheckWallTelescope

/-!
# A spatial detector with no specified parity

An arbitrary detector on a patch can give an odd detector at the
same position on a wider patch. The allowed increase in physical
half-width is at most half the number of spatial translation steps.
The two costs are the second difference and the endpoint difference
divided by the number of steps.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

variable {g : GaugeGroup} {l : ℕ+} {T N w R : ℕ}
  (σ : Equiv.Perm Axis) (y : Site l)
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {a f : C(Configuration g l,ℂ)}

theorem displace (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : OnWalls T (a.comp (frame σ g y))) (i : ℕ) :
    let D := a.comp (frame σ g y)
    WallContrast.contrast (wilsonLaw g l β ν) (advance g l (2*(i*R)))
      (f.comp (restore σ y g)) ((1/2:ℝ) • a) =
      rp ν β D f - rp ν β (copiesAt z D (2*i)) f - rp ν β D D/4 := by
  have b : copiesAt z (a.comp (frame σ g y)) (2*i) =
      (a.comp (advance g l (2*(i*R)))).comp (frame σ g y) := by
    rw [moved_copies σ y z e,Nat.mul_assoc]
    rfl
  dsimp only
  rw [WallContrast.scaled,frame_pair,frame_pair,normalized_cost σ y ν β h u,
    ← b,wall_rp ν β h u,wall_rp ν β h (copies_wall z u _)]
  ring

theorem parity_recovery (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (r : σ.symm timeAxis ≠ timeAxis) (p : 0 < N)
    (room : 2*((w+N)*R) < l.val) (u : Reads (patch σ y (w*R) T) a)
    (v : InSlab T (f-copiesAt z f N)) (j : InSlab T (moved (gradient f z) z-gradient f z))
    {E : ℝ} (k : 0 ≤ E)
    (q : E ≤ score (wilsonLaw g l β ν) (gradient f z) (a.comp (frame σ g y)))
    (short : 16*rp ν β (f-copiesAt z f N) (f-copiesAt z f N) ≤ (N:ℝ)^2*E)
    (step : 16*rp ν β (moved (gradient f z) z-gradient f z)
      (moved (gradient f z) z-gradient f z) ≤ E) :
    ∃ m, w ≤ m ∧ 2*(m-w) ≤ N ∧
      E/64 ≤ oddScore ν β (m*R) σ y T (gradient f z) := by
  have t := ((patch_mem σ y).mp u).2
  obtain ⟨i,b,x⟩ := detector_drop ν β z h t v j p k q short step
  have d : 2*(w*R+i*R) < l.val := by
    rw [← Nat.add_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right R (by omega))) room
  have s : Reads (patch σ y (w*R) T) ((1/2:ℝ) • a) :=
    fun U V a' => congrArg ((1/2:ℝ) • ·) (u U V a')
  have c := reflect_change σ y ν β r (i*R) d (gradient f z) _ s
    ((displace σ y ν β z (f := gradient f z) h e t i).symm ▸ x :
      E/4 ≤ WallContrast.contrast (wilsonLaw g l β ν) (advance g l (2*(i*R)))
        ((gradient f z).comp (restore σ y g)) ((1/2:ℝ) • a))
  rw [show E/4/16 = E/64 by ring,← Nat.add_mul] at c
  rcases c with c|c
  · exact ⟨w,le_rfl,by omega,c⟩
  exact ⟨w+i,by omega,by omega,c⟩

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.displace
#print axioms WilsonPublicCheck.SideMirror.parity_recovery
