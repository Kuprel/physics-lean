import FromAxioms.HiggsTerms
import FromAxioms.GaugeMasses
import FromAxioms.QuarkPhase

/-!
# Mass terms from the allowed chiral couplings

The one-doublet model has no right-handed neutrino. Each of its three
allowed Yukawa terms has an arbitrary complex family matrix. Evaluate
the direct and conjugate doublets on the same neutral vacuum used for
the vector masses. No numerical Yukawa couplings or mixing angles are
fixed by this argument.
-/
namespace FromAxioms.BrokenFamily
noncomputable section
open Matrix HiggsTerms YukawaSpectrum QuarkConvention Charges AnomalyTraces
open scoped ComplexConjugate

def doublet (v : ℝ) : Scalar → WeakDoublet.Vec
  | .direct => WeakDoublet.vacuum ((v / Real.sqrt 2 : ℝ) : ℂ)
  | .conjugate =>
    let H := WeakDoublet.vacuum ((v / Real.sqrt 2 : ℝ) : ℂ)
    ![conj (H 1), -conj (H 0)]

def component : Singlet → Fin 2
  | .up => 0
  | .down | .electron => 1

theorem selection {q e : ℝ} (h : Cancel (family q e)) (L : Doublet) (R : Singlet)
    (H : Scalar) (allowed : -left q e L + charge H + right q e R = 0) (v : ℝ) :
    doublet v H (component R) = ((v / Real.sqrt 2 : ℝ) : ℂ) ∧
    ∀ i ≠ component R, doublet v H i = 0 := by
  rcases (yukawa h L R H).mp allowed with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals
    constructor
    · simp [doublet,WeakDoublet.vacuum,component]
    · intro i
      fin_cases i <;> simp [doublet,WeakDoublet.vacuum,component]

theorem broken_mass {q e : ℝ} (h : Cancel (family q e)) (L : Doublet) (R : Singlet)
    (H : Scalar) (allowed : -left q e L + charge H + right q e R = 0)
    {v : ℝ} (hv : 0 < v) {n : ℕ} (Y : Mat n) :
    ∃ b : BasisPair Y, (∀ i, 0 ≤ mass v Y i) ∧
      b.Lᴴ * (doublet v H (component R) • Y) * b.R =
        diagonal (fun i => (mass v Y i : ℂ)) := by
  obtain ⟨b⟩ := svd Y
  rw [(selection h L R H allowed v).1]
  exact ⟨b,fermions v hv.le Y b⟩

theorem neutrino {q e : ℝ} (h : Cancel (family q e)) (R : Singlet)
    (H : Scalar) (allowed : -left q e .lepton + charge H + right q e R = 0) (v : ℝ) :
    doublet v H 0 = 0 := by
  rcases (yukawa h .lepton R H).mp allowed with ⟨he,_⟩|⟨he,_⟩|⟨_,rfl,rfl⟩
  · cases he
  · cases he
  · simp [doublet,WeakDoublet.vacuum]

theorem ckm (up down : CKM) :
    ∃ u : BasisPair up, ∃ d : BasisPair down, (mixing u d)ᴴ * mixing u d = 1 ∧
      ∃ σ τ : Equiv.Perm Index, ∃ p q, MassRephasing.Phases p ∧ MassRephasing.Phases q ∧
      ∃ a b c r s : ℝ, ∃ z : ℂ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ r ∧ 0 ≤ s ∧
        a^2 + b^2 + c^2 = 1 ∧ a^2 + r^2 + s^2 = 1 ∧ ‖z‖ = 1 ∧
        MassRephasing.change ((mixing u d).submatrix σ τ) p q =
          QuarkPhase.parametrization a b c r s z := by
  obtain ⟨u⟩ := svd up
  obtain ⟨d⟩ := svd down
  have hu := (currents u d).2.2.2
  exact ⟨u,d,hu,QuarkPhase.one_phase hu⟩

end
end FromAxioms.BrokenFamily
