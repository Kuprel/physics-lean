import checks.CheckWallSusceptibility
import checks.CheckWallRuns
import checks.CheckWallDrop

/-!
# A three-moment test with no parity constraint

For a slab detector a compute its overlap with the target at just one
position, its own second moment, and the second moment of the sum of
N copies. No overlaps at the other N−1 positions are required.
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

variable {g : GaugeGroup} {l : ℕ+} {T N L k w R : ℕ} {a f : C(Configuration g l,ℂ)}
  (σ : Equiv.Perm Axis) (y : Site l)
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l)

def rowScore (N L : ℕ) (f a : C(Configuration g l,ℂ)) :=
  (N:ℝ)*score (wilsonLaw g l β ν) f (a.comp (frame σ g y)) - chainMoment ν β a L N

theorem bundle_chain (e : z.val = sites σ l (jump l R)) (n w : ℕ) (a : C(Configuration g l,ℂ)) :
    bundle z (a.comp (frame σ g y)) (2*w) n = (chain n (w*R) a).comp (frame σ g y) := by
  have s (i : Fin n) : copiesAt z (a.comp (frame σ g y)) (i.val*(2*w)) =
      (later (2*i.val*(w*R)) a).comp (frame σ g y) := by
    rw [moved_copies σ y z e,show i.val*(2*w)*R = 2*i.val*(w*R) by ring]
  apply ContinuousMap.ext
  intro U
  simp only [bundle,ContinuousMap.sum_apply,s,chain,ContinuousMap.comp_apply]

theorem chain_patch (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (h : 2*(k*(w*R)) < l.val) :
    Reads (patch σ y (k*(w*R)) T) (chain k (w*R) a) := by
  obtain ⟨s,v⟩ := (patch_mem σ y).mp u
  refine (patch_mem σ y).mpr ⟨?_,?_⟩
  · have m (i : Fin k) : InSlab (2*(k*(w*R))) (later (2*i.val*(w*R)) a) := by
      apply Rectangle.later_in h _ s
      rw [← Nat.add_mul,← Nat.mul_assoc 2 k]
      exact Nat.mul_le_mul_right (w*R) (by omega : 2+2*i.val ≤ 2*k)
    intro U V t
    simp only [chain,ContinuousMap.sum_apply,fun i => m i U V t]
  rw [← bundle_chain σ y z e]
  exact bundle_wall z v _ _

theorem row_cost (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (r : N*(w*R) ≤ T) (p : 2*(w*R) < l.val)
    (n : 0 < N) (j : k ≤ N) :
    let B := bundle z (a.comp (frame σ g y)) (2*w) k
    rp ν β B B ≤ k*(moment (wilsonLaw g l β ν) a a + chainMoment ν β a (w*R) N/N) := by
  have v := bundle_wall z ((patch_mem σ y).mp u).2 (2*w) k
  dsimp only
  rw [bundle_chain σ y z e] at v ⊢
  rw [← normalized_cost σ y ν β h v]
  exact chain_control ν β h ((patch_mem σ y).mp u).1 p n r j

theorem row_drop (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (u : Reads (patch σ y (w*R) T) a) (n : 0 < N) (p : 0 < w)
    (r : 2*(N*(w*R)) ≤ T)
    (v : InSlab T f) (d : InSlab T (moved f z-f)) {P B t : ℝ}
    (p' : 0 < P) (b : 0 < B) (s : 0 < t) (good : 0 < rp ν β f f)
    (m : ((N:ℝ)*(2*w))^2 ≤ P*t)
    (q : t*rp ν β (moved f z-f) (moved f z-f) ≤ B*rp ν β f f)
    (base : 4*rp ν β f f ≤ rowScore σ y ν β N (w*R) f a) :
    ∃ k, 0 < k ∧ k ≤ N ∧ ∃ j < N, WallRun.ratio B P*rp ν β f f/4 ≤
      WallContrast.contrast (wilsonLaw g l β ν) (advance g l (2*(j*(w*R))))
        (f.comp (restore σ y g)) ((1/4:ℝ) • chain k (w*R) a) := by
  have w0 := ((patch_mem σ y).mp u).2
  have np : 0 < (N:ℝ) := by exact_mod_cast n
  have g0 : 0 < 2*T := lt_of_lt_of_eq l.property h
  have sm : 2*(w*R) < l.val := by
    have := Nat.le_mul_of_pos_left (w*R) n
    rw [h]
    omega
  let D := moment (wilsonLaw g l β ν) a a + chainMoment ν β a (w*R) N/N
  have x : 0 ≤ D := add_nonneg (square_pos _ _ _) (div_nonneg (square_pos _ _ _) np.le)
  have score' : 4*rp ν β f f ≤ (N:ℝ)*(2*rp ν β (a.comp (frame σ g y)) f-D) := by
    rw [rowScore,score,wall_rp ν β h w0,wall_rp ν β h w0] at base
    unfold D
    rw [normalized_cost σ y ν β h w0]
    field_simp
    linarith only [base]
  rw [show 2*(w:ℝ) = ((2*w:ℕ):ℝ) by push_cast; rfl] at m
  obtain ⟨k,kp,kl,j,jl,c⟩ := choose_bundle ν β z h w0 v d n (by positivity : 0 < 2*w)
    p' b s good m q x score' (fun _ t0 => row_cost σ y ν β z h e u (by omega) sm n t0)
  have k0 := bundle_wall z w0 (2*w) k
  have k1 := copies_wall z k0 (j*(2*w))
  rw [bundle_chain σ y z e] at k0 k1 c
  have eq : copiesAt z ((chain k (w*R) a).comp (frame σ g y)) (j*(2*w)) =
      ((chain k (w*R) a).comp (advance g l (2*(j*(w*R))))).comp (frame σ g y) := by
    rw [moved_copies σ y z e,show j*(2*w)*R = 2*(j*(w*R)) by ring]
    rfl
  refine ⟨k,kp,kl,j,jl,?_⟩
  rw [WallContrast.scaled,frame_pair,frame_pair,normalized_cost σ y ν β h k0,← eq,
    wall_rp ν β h k0,wall_rp ν β h k1]
  exact c

theorem row_yields_odd (h : l.val = 2*T) (e : z.val = sites σ l (jump l R))
    (perp : σ.symm timeAxis ≠ timeAxis) (u : Reads (patch σ y (w*R) T) a)
    (n : 0 < N) (p : 0 < w) (r : 2*(N*(w*R)) ≤ T)
    (v : InSlab T f) (d : InSlab T (moved f z-f)) {P B t : ℝ}
    (p' : 0 < P) (b : 0 < B) (s : 0 < t) (good : 0 < rp ν β f f)
    (m : ((N:ℝ)*(2*w))^2 ≤ P*t)
    (q : t*rp ν β (moved f z-f) (moved f z-f) ≤ B*rp ν β f f)
    (base : 4*rp ν β f f ≤ rowScore σ y ν β N (w*R) f a) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2*N ∧
      WallRun.ratio B P/64*rp ν β f f ≤ oddScore ν β ((d*w)*R) σ y T f := by
  obtain ⟨k,kp,kl,j,jl,c⟩ := row_drop σ y ν β z h e u n p r v d p' b s good m q base
  have small : 2*(k*(w*R)+j*(w*R)) < l.val := by
    by_cases g : w*R = 0
    · simp only [g,mul_zero,zero_add]
      exact l.property
    have e1 := Nat.mul_le_mul_right (w*R) kl
    have e2 := Nat.mul_lt_mul_of_pos_right jl (Nat.pos_of_ne_zero g)
    rw [h]
    omega
  have b0 := chain_patch σ y z e u (by omega : 2*(k*(w*R)) < l.val)
  have s0 := reflect_change σ y ν β perp (j*(w*R)) small f _ (T:=T)
    (fun U V r => congrArg ((1/4:ℝ) • ·) (b0 U V r)) c
  rw [show WallRun.ratio B P*rp ν β f f/4/16 = WallRun.ratio B P/64*rp ν β f f by ring] at s0
  rcases s0 with y0|y1
  · exact ⟨k,kp,by omega,by rwa [Nat.mul_assoc]⟩
  exact ⟨k+j,by omega,by omega,by rwa [Nat.mul_assoc,Nat.add_mul]⟩

theorem odd_row_score (h : l.val = 2*T) (p : OddBlock L a) (v : OnWalls T (a.comp (frame σ g y)))
    (r : N*L ≤ T) (sm : 2*L < l.val) :
    (N:ℝ)*score (wilsonLaw g l β ν) f (a.comp (frame σ g y))/2 ≤
      rowScore σ y ν β N L f ((1/2:ℝ) • a) := by
  have t := WallPrefix.concave _ (row_symmetric ν β (oddPart L a) L)
    (row_shift ν β _ _) (fun i j => row_odd ν β h p.1 sm i ((Nat.mul_le_mul_right _ j).trans r)) le_rfl
  rw [odd_fixed L p.2,← chain_as_row] at t
  simp only [rowEntry,mul_zero,zero_mul,Rectangle.later_zero] at t
  rw [normalized_cost σ y ν β h v,← wall_rp ν β h v] at t
  have y0 : chain N L ((1/2:ℝ) • a) = (1/2:ℝ) • chain N L a := by
    apply ContinuousMap.ext
    intro U
    simp only [chain,later,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      ContinuousMap.comp_apply,Finset.smul_sum]
  rw [rowScore,chainMoment,y0]
  change _ ≤ (N:ℝ)*score _ f ((1/2:ℝ) • a.comp (frame σ g y)) - _
  unfold chainMoment at t
  simp only [score,moment_id,scale_left,scale_right] at t ⊢
  linarith only [t]

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.rowScore
#print axioms WilsonPublicCheck.SideMirror.bundle_chain
#print axioms WilsonPublicCheck.SideMirror.chain_patch
#print axioms WilsonPublicCheck.SideMirror.row_cost
#print axioms WilsonPublicCheck.SideMirror.row_drop
#print axioms WilsonPublicCheck.SideMirror.row_yields_odd
#print axioms WilsonPublicCheck.SideMirror.odd_row_score
