import checks.CheckWallSeedResponse

/-!
# A construction from the four readings of one observable

The seed has longitudinal support at most L and may use the
full transverse extent of the two walls. Add L consecutive
translates, then scale the sum using its measured response.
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

variable {w R L J : ℕ} (σ : Equiv.Perm Axis) (y : Site l)

def seedTrial (L W : ℕ) (X : ℝ) (f a : C(Configuration g l,ℂ)) :=
  ∃ B : ℝ, 0 < B ∧ seedBound ν β z L a B ∧
    X*B ≤ L * (cross (sample ν β z f a) L W 0)^2

theorem seed_build (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : InSlab (L*R) a) (v : OnWalls T (a.comp (frame σ g y))) (p : L ≤ w)
    (t : 0 < L) (sm : 2*(w*R) < l.val) {X : ℝ}
    (j : seedTrial ν β z L (2*w) X f (a.comp (frame σ g y))) :
    ∃ c, Reads (patch σ y (w*R) T) c ∧
      X ≤ (L:ℝ)^2 * changeScore σ y ν β (w*R) (gradient f z) c := by
  obtain ⟨B,b,q,d⟩ := j
  obtain ⟨c,r,y₁⟩ := assemble z σ y e u v p sm
  obtain ⟨s,s₁⟩ := seed_scale t b (sum_seed ν β z h v q) d
  refine ⟨s • c,fun U V h => congrArg (s • ·) (r U V h),?_⟩
  rw [contrast_at ν β z σ y h e r,y₁,row_cross ν β z h v]
  exact s₁

theorem seed_extract (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (p : 0 < w) {X : ℝ} (x : 0 < X)
    (q : X ≤ wideScore ν β z (2*w) f (a.comp (frame σ g y))) :
    ∃ J : ℕ, (J=2 ∨ J=3) ∧ ∃ y', Reads (patch σ y' (w*R) T) a ∧
      seedTrial ν β z (2*w) (J*(2*w)) (X/4) f (a.comp (frame σ g y')) := by
  have v := ((patch_mem σ y).mp u).2
  rw [wide_read ν β z h v] at q
  obtain ⟨J,b,i,t⟩ := seed_choice q
  obtain ⟨B,l₀,k,m⟩ := seed_price (L:=2*w) (by positivity) x
    (reflection_positive ν β h _ (in_half v)) t
  obtain ⟨y',r,d⟩ := place z σ y e u i 1
  rw [one_smul] at r
  refine ⟨J,b,y',r,B,l₀,?_,?_⟩
  · rw [d]
    apply basic_seed ν β z h (copies_wall z v i)
    rwa [copies_square]
  rw [d,sample_eq ν β z h (copies_wall z v i)]
  simpa only [cross,rise,observe,copies_chain,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using m

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.seedTrial
#print axioms WilsonPublicCheck.SideMirror.seed_build
#print axioms WilsonPublicCheck.SideMirror.seed_extract
