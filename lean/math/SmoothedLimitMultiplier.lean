import math.SmoothedLimitLog
import math.StoneCore

/-!
# The same regularized phase acts on the continuum and every cutoff
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open StoneSpectral StoneMultiplier Complex
open scoped InnerProductSpace ComplexConjugate

def bandPhase (t : ℝ) : ComplexBand := mode (lift coord) (lift weight) t

theorem bandPhase_cont : Continuous bandPhase := continuous_mode _ _

namespace Sample
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {M : Sample X E} (m : M.Cyclic)

def spectrumModel : Model Band E where
  calcOp := M.cc
  cont := M.cc_cont
  r := lift coord
  b := lift weight
  real z _ := by simp [lift]
  dense := by rw [M.cc_coord]; exact dense m

theorem on_step (t : ℝ) (x : E) :
    (flow (spectrumModel m)).U t (M.T x) = M.cc (bandPhase t) x := by
  have e := on_range (spectrumModel m) t x
  have r : R (spectrumModel m) = M.T := M.cc_coord
  rw [r] at e
  exact e

theorem spectral_invariant (x : E) (t : ℝ) :
    M.T ((flow (spectrumModel m)).U t x) = (flow (spectrumModel m)).U t (M.T x) := by
  refine (dense m).induction_on x (isClosed_eq
    (M.T.continuous.comp ((flow (spectrumModel m)).U t).continuous)
    (((flow (spectrumModel m)).U t).continuous.comp M.T.continuous)) fun y => ?_
  rw [on_step,on_step,← M.cc_coord,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← map_mul,← map_mul,mul_comm]

theorem spectral_graph (x : E) :
    (M.T x,M.calculus weight x) ∈ (Stone.generator (flow (spectrumModel m))).graph := by
  rw [← M.cc_coord,← M.cc_real]
  exact StoneSpectral.graph (spectrumModel m) x

theorem same_time : flow (spectrumModel m) = time m := by
  let F := flow (spectrumModel m)
  have t : CyclicIsometry.Total M.T := by
    intro x e
    have k := (dense m).equalizer (continuous_id.inner (𝕜 := ℂ) (continuous_const (y := x)))
      (continuous_const (y := 0)) (funext e)
    exact inner_self_eq_zero.mp (congrFun k x)
  have d (x : E) : HasDerivAt (fun t => F.U t (M.T x)) (-I • M.calculus weight x) 0 := by
    obtain ⟨v,a,b⟩ := (Stone.generator F).mem_graph_iff.mp (spectral_graph m x)
    change v.val = M.T x at a
    change Stone.generator F v = M.calculus weight x at b
    rw [← a,← b]
    exact Stone.at_zero F v
  have e := StoneCore.graph_closed_span F M.T (M.calculus weight) t d
    (fun x u => ⟨F.U u x,spectral_invariant m x u⟩)
  apply StoneConverse.flow_unique
  rw [generates]
  apply Stone.maximal (Stone.self_adjoint F) (HeatGenerator.symmetric _)
  apply LinearPMap.le_of_le_graph
  rw [← e]
  apply Submodule.topologicalClosure_minimal _ _ (self_adjoint m).isClosed
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact log_graph m x

theorem bandPhase_apply (t : ℝ) (x : E) :
    (time m).U t (M.T x) = M.cc (bandPhase t) x := by
  rw [← same_time m]
  exact on_step m t x

theorem commute (t : ℝ) (x : E) : M.T ((time m).U t x) = (time m).U t (M.T x) := by
  rw [← same_time m]
  exact spectral_invariant m x t

end Sample

end
end Theory.EuclideanWord
