import math.TraceWords
import math.SingletDynamics
import math.FieldDuality

/-!
# Closed observables for the finite-rank oscillator dictionary

Trace words are total in both completed spaces. Their formal adjoint
pairing gives closed fields by graph closure on this common core.
One unitary matches the fields, domains, ground states and dynamics.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock Submodule CyclicIsometry
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n]

theorem word_span {f : Poly (Entry n)} (hf : f ∈ singlets n) :
    f ∈ span ℂ (Set.range (matrixWord (n := n))) := by
  let S := span ℂ (Set.range (matrixWord (n := n)))
  have power (i : Fin (n-1)) (p : Poly (Entry n)) (hp : p ∈ S) :
      matrixPower n (i.val+2) * p ∈ S := by
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨w,rfl⟩ := h
      exact subset_span ⟨(i,true)::w,rfl⟩
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ a b => rw [mul_add]; exact S.add_mem a b
    | smul a x _ h => rw [mul_smul_comm]; exact S.smul_mem a h
  have stable : ∀ p ∈ S, f * p ∈ S := by
    rw [generators_finite, finiteTraces] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f h =>
      obtain ⟨i,rfl⟩ := h
      exact power i
    | algebraMap c =>
      intro p h
      rw [← Algebra.smul_def]
      exact S.smul_mem c h
    | add f g _ _ a b =>
      intro p h
      rw [add_mul]
      exact S.add_mem (a _ h) (b _ h)
    | mul f g _ _ a b =>
      intro p h
      rw [mul_assoc]
      exact a _ (b _ h)
  simpa only [mul_one] using stable 1 (subset_span ⟨[],rfl⟩)

def matrixState (w : List (Letter n)) : MatrixSpace n :=
  matrixVector n ⟨matrixWord w,matrixWord_mem w⟩

def particleState (w : List (Letter n)) : ParticleSpace n :=
  particleVector n ⟨particleWord w,particleWord_mem w⟩

theorem match_word (w : List (Letter n)) :
    unitary n (matrixState w) = particleState w := by
  rw [matrixState, unitary_apply, particleState]
  exact congrArg (particleVector n) (Subtype.ext (word_radial w))

theorem matrix_total (n : ℕ) [NeZero n] : Total (matrixState (n := n)) := by
  intro x h
  apply ClosedImage.total (matrixIn n) x
  intro f
  change ⟪embed f.val,x.val⟫_ℂ = 0
  have hf := word_span f.property
  generalize f.val = p at hf ⊢
  induction hf using Submodule.span_induction with
  | mem p hp => obtain ⟨w,rfl⟩ := hp; exact h w
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, inner_add_left, a, b, add_zero]
  | smul a _ _ e => rw [map_smul, inner_smul_left, e, mul_zero]

theorem particle_total (n : ℕ) [NeZero n] : Total (particleState (n := n)) := by
  intro y h
  obtain ⟨x,rfl⟩ := (unitary n).surjective y
  rw [map_eq_zero_iff _ (unitary n).injective]
  apply matrix_total n
  intro w
  rw [← (unitary n).inner_map_map, match_word, h]

theorem matrix_core (n : ℕ) [NeZero n] : FieldGraph.Core (matrixState (n := n)) flip where
  cyclic := matrix_total n
  adjoint a l r :=
    operate_pair (e := Prod.swap) (fun _ => rfl) (matrix_homogeneous n) a
      (matrixWord l) (matrixWord r)

theorem particle_core (n : ℕ) [NeZero n] : FieldGraph.Core (particleState (n := n)) flip where
  cyclic := particle_total n
  adjoint a l r := by
    change ⟪unitFactor n • embed (particleWord (a::l)),unitFactor n • embed (particleWord r)⟫_ℂ =
      ⟪unitFactor n • embed (particleWord l),unitFactor n • embed (particleWord (flip a::r))⟫_ℂ
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, particleWord,
      particleWord, operate_pair (e := id) (fun _ => rfl) (particle_homogeneous n)]

theorem correlations (w : List (Letter n)) :
    FieldGraph.value matrixState w = FieldGraph.value particleState w := by
  rw [FieldGraph.value, FieldGraph.value, ← match_word, ← match_word,
    LinearIsometryEquiv.inner_map_map]

theorem implements (n : ℕ) [NeZero n] :
    FieldGraph.Implements matrixState particleState (matrixFlow n) (particleFlow n) (unitary n) :=
  ⟨FieldGraph.of_words (matrix_core n) (particle_core n) match_word, generators n⟩

theorem observable_domain (a : Letter n) (x : MatrixSpace n) :
    x ∈ (FieldGraph.field matrixState a).domain ↔
      unitary n x ∈ (FieldGraph.field particleState a).domain :=
  (implements n).field_domains a x

theorem dictionary (n : ℕ) [NeZero n] :
    CyclicDictionary.Dictionary (FieldGraph.probe matrixState) (FieldGraph.probe particleState)
      (empty n) (filled n) (unitary n) :=
  (FieldGraph.corresponds_iff (matrix_core n) (particle_core n)).mp (implements n).1

end
end Theory.MatrixOscillator
