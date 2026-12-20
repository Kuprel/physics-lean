import math.ScalarCutoff

/-!
# Vacuum and one-particle transitions of capped scalar modes

Use independent matrix units between the vacuum and one-particle
states on the two sides. The sources are arbitrary smooth compact
time profiles for these transitions.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.TraceBasis
open InnerProductSpace HamiltonianDictionary
open scoped InnerProductSpace

def scalarZ (n : ℕ) :=
  CompactDrive.functional (cappedTime n) (transition (oneBulk n)) (vacuum (allowed n))

variable {n : ℕ} [NeZero n]

theorem compare_transform (a : Transition n) (x : Capped n) :
    toMatrix n (transition (oneBulk n) a x) = transition (oneTrace n) a (toMatrix n x) := by
  rw [transition,transition,rankOne_apply,rankOne_apply,map_smul,
    ← compare_single,← compare_single,LinearIsometryEquiv.inner_map_map]

theorem compare_generator (n : ℕ) [NeZero n] :
    Conjugates (Stone.generator (cappedTime n)) (Stone.generator (matrixFlow n)) (toMatrix n) :=
  HamiltonianDictionary.transport compare_time

theorem compare_sources (J : CompactDrive.Source (Transition n)) : scalarZ n J = traceZ n J := by
  rw [scalarZ,traceZ,← compare_vacuum]
  exact CompactDrive.matching _ _ _ compare_time compare_transform

theorem normalized (n : ℕ) [NeZero n] :
    scalarZ n (CompactDrive.silent _) = 1 ∧ traceZ n (CompactDrive.silent _) = 1 := by
  rw [compare_sources]
  exact ⟨(normalized_source n).2,(normalized_source n).2⟩

theorem capped_duality (n : ℕ) [NeZero n] :
    CyclicDictionary.Duality (vacuum (allowed n)) (empty n)
      (action (cappedTime n)) (action (matrixFlow n))
      (fun a => transition (oneBulk n) a) (fun a => transition (oneTrace n) a)
      (scalarZ n) (traceZ n) :=
  ⟨toMatrix n,compare_vacuum n,compare_time,compare_transform,compare_sources⟩

end
end Theory.KaluzaKlein
