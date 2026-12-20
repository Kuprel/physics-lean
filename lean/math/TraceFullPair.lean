import math.TraceNormalEquation
import math.TracePairCore

/-!
# A total set for a trace graph and its orthogonal complement

A vector along a graph and one normal to it can be subtracted
to give an arbitrary polynomial in the first component alone.
The second component and both completions follow by linearity
and density. The tests use only words of the original alphabet.
-/
namespace Theory.MatrixOscillator.TraceCap
noncomputable section
set_option autoImplicit false
open DoubleCommutant GraphDictionary Submodule
open RelativeGraph (vec)

variable {n : ℕ} [NeZero n]

def polynomial (w : List (Letter n)) : relative n := ⟨particleWord w,particleWord_mem w⟩

theorem span_all (p : relative n) :
    p ∈ span ℂ (Set.range (polynomial (n := n))) := by
  obtain ⟨q,rfl⟩ := (correspondence n).surjective p
  have t := PairMode.algebraic_span q
  induction t using Submodule.span_induction with
  | mem q h =>
    obtain ⟨w,rfl⟩ := h
    exact subset_span ⟨w,Subtype.ext (word_radial w).symm⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
  | smul c _ _ u => rw [map_smul]; exact smul_mem _ c u

theorem full (a : Letter n) (S : Submodule ℂ (Pair (ParticleSpace n)))
    (closed : IsClosed (S : Set (Pair (ParticleSpace n))))
    (graph : ∀ w, vec (particleState w) (particleState (a::w)) ∈ S)
    (normal : ∀ w, vec (-particleState (flip a::w)) (particleState w) ∈ S) :
    S = ⊤ := by
  let j := particleVector n
  have test (p : relative n) :
      vec (j p) (j (step a p)) ∈ S ∧ vec (-j (step (flip a) p)) (j p) ∈ S := by
    have t := span_all p
    induction t using Submodule.span_induction with
    | mem p h =>
      obtain ⟨w,rfl⟩ := h
      exact ⟨graph w,normal w⟩
    | zero =>
      simp only [map_zero,neg_zero]
      exact ⟨S.zero_mem,S.zero_mem⟩
    | add _ _ _ _ u v =>
      simp only [map_add,neg_add]
      exact ⟨S.add_mem u.1 v.1,S.add_mem u.2 v.2⟩
    | smul c p _ u =>
      simp only [map_smul,← smul_neg]
      exact ⟨S.smul_mem c u.1,S.smul_mem c u.2⟩
  have left (x : ParticleSpace n) : inject false x ∈ S := by
    refine (particle_dense n).induction_on x (closed.preimage (inject false).continuous) ?_
    intro p
    obtain ⟨q,h⟩ := solve a p
    have t := S.sub_mem (test q).1 (test (step a q)).2
    change vec (j q - -j (step (flip a) (step a q))) (j (step a q) - j (step a q)) ∈ S at t
    rw [sub_neg_eq_add,← map_add,h,sub_self] at t
    exact t
  have right (y : ParticleSpace n) : inject true y ∈ S := by
    refine (particle_dense n).induction_on y (closed.preimage (inject true).continuous) ?_
    intro p
    have t := S.add_mem (left (j (step (flip a) p))) (test p).2
    change vec (j (step (flip a) p) + -j (step (flip a) p)) (0+j p) ∈ S at t
    rw [add_neg_cancel,zero_add] at t
    exact t
  apply top_unique
  intro z _
  rw [← decompose z]
  exact S.add_mem (left _) (right _)

end
end Theory.MatrixOscillator.TraceCap
