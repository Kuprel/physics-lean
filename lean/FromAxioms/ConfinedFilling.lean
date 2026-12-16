import FromAxioms.SlaterSpectrum

/-! # Filling the spin orbitals of a compact-resolvent Hamiltonian

The admissible states are arbitrary normalized antisymmetric tensor
amplitudes of finite energy. No global ordering by energy is required.
Only the sets below and at the Fermi level need to be identified.
-/
namespace FromAxioms.ConfinedOrbitals.Trap
open SlaterSector Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Trap H)
abbrev Label := T.Index × Fin 2
def level (i : T.Label) := T.energy i.1

variable [LinearOrder T.Label] {n : ℕ}

theorem determinant (s : Config T.Label n) (q : Tuple T.Label n) :
    slater s q =
      (Matrix.of fun i j => ⟪T.spinBasis (q i), T.spinBasis (sorted s j)⟫_ℂ).det / root n := by
  simp only [slater,det,orthonormal_iff_ite.mp T.spinBasis.orthonormal]
  congr! 4
  funext j
  split_ifs <;> rfl

omit [CompleteSpace H] in
theorem diagonalization (s : Config T.Label n) :
    Anti (slater s) ∧ HasSum (fun q => ‖slater s q‖^2) 1 ∧
    ∀ q, independent T.level (slater s) q =
      (OrbitalFilling.energy T.level s.val : ℂ) * slater s q :=
  ⟨alternating s,unit s,SlaterSector.eigen T.level s⟩

omit [CompleteSpace H] in
theorem minimum (L G : Finset T.Label) (μ : ℝ) (k : ℕ)
    (hl : ∀ i, i ∈ L ↔ T.level i < μ) (hg : ∀ i, i ∈ G ↔ T.level i = μ)
    (hn : n = L.card + k) (ψ : Tuple T.Label n → ℂ) (h : Anti ψ)
    (norm : HasSum (fun q => ‖ψ q‖^2) 1)
    (E : ℝ) (expect : HasSum (fun s : Config T.Label n =>
      ‖coeff ψ s‖^2 * OrbitalFilling.energy T.level s.val) E) :
    OrbitalFilling.energy T.level L + k*μ ≤ E ∧
    ∃ C : Finset (Finset T.Label), C.card = G.card.choose k ∧
      ∀ S, S ∈ C ↔ S.card = n ∧
        OrbitalFilling.energy T.level S = OrbitalFilling.energy T.level L + k*μ := by
  refine ⟨?_,by rw [hn]; exact OrbitalFilling.multiplicity _ _ _ _ _ hl hg⟩
  have low (s : Config T.Label n) : OrbitalFilling.energy T.level L + k*μ ≤
      OrbitalFilling.energy T.level s.val := by
    have e := OrbitalFilling.difference T.level s.val L μ
    rw [s.property.trans hn,Nat.cast_add,add_sub_cancel_left] at e
    rw [← sub_nonneg,e]
    exact add_nonneg (Finset.sum_nonneg fun i hi =>
      sub_nonneg.mpr (not_lt.mp fun ht => (Finset.mem_sdiff.mp hi).2 ((hl i).mpr ht)))
      (Finset.sum_nonneg fun i hi => sub_nonneg.mpr ((hl i).mp (Finset.mem_sdiff.mp hi).1).le)
  simpa using hasSum_le (fun s => mul_le_mul_of_nonneg_left (low s) (sq_nonneg _))
    (((parseval h _).mp norm).mul_right (OrbitalFilling.energy T.level L + k*μ)) expect
end
end FromAxioms.ConfinedOrbitals.Trap
