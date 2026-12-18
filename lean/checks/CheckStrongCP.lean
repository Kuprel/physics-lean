import problems.math.UnsolvedTargets
import math.FamilyQuartets
import math.ThetaRotor

/-!
# Strong CP as a mathematical existence question

Choose two nonsingular three-family sectors with a nonzero CP-odd mixing
quartet. Give the angular degree of freedom a periodic potential whose offset
is computed from those same matrices. This construction specifies the
potential as part of the model. It makes no claim that QCD generates it.

Run `lake env lean checks/CheckStrongCP.lean` from the lean directory.
-/
namespace StrongCPExample
open Theory Theory.FamilyMixing Theory.YukawaSpectrum Set UnsolvedTargets
noncomputable section

def potential (φ θ a : ℝ) : ℝ := 1 - Real.cos (θ + φ + a)

theorem phase_periodic (φ θ : ℝ) :
    Function.Periodic (potential φ θ) (2 * Real.pi) := by
  intro a
  unfold potential
  rw [← add_assoc, Real.cos_add_two_pi]

theorem minimizes_iff (φ θ a : ℝ) :
    IsMinOn (potential φ θ) univ a ↔ ∃ k : ℤ, θ + φ + a = 2 * Real.pi * k := by
  have h₀ : potential φ θ (-(θ + φ)) = 0 := by simp [potential]
  have hpos (b : ℝ) : 0 ≤ potential φ θ b := sub_nonneg.mpr (Real.cos_le_one _)
  constructor
  · intro h
    have ha : potential φ θ a ≤ potential φ θ (-(θ + φ)) := h (mem_univ _)
    rw [h₀] at ha
    have hz : potential φ θ a = 0 := le_antisymm ha (hpos a)
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (sub_eq_zero.mp hz).symm
    exact ⟨k, hk.symm.trans (mul_comm _ _)⟩
  · rintro ⟨k,hk⟩
    have he : Real.cos (θ + φ + a) = 1 :=
      (Real.cos_eq_one_iff _).mpr ⟨k,(mul_comm _ _).trans hk.symm⟩
    intro b _
    exact (show potential φ θ a = 0 by rw [potential,he,sub_self]).le.trans (hpos b)

/-- A rotor with angle a and conjugate momentum p, in units of inertia one. -/
def hamiltonian (φ θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + potential φ θ z.1

theorem vacuum_iff (φ θ a p : ℝ) :
    IsMinOn (hamiltonian φ θ) univ (a,p) ↔
      p = 0 ∧ ∃ k : ℤ, θ + φ + a = 2 * Real.pi * k := by
  rw [← minimizes_iff]
  constructor
  · intro h
    have cmp (b : ℝ) : p ^ 2 / 2 + potential φ θ a ≤ 0 ^ 2 / 2 + potential φ θ b :=
      h (show (b,(0:ℝ)) ∈ univ from mem_univ _)
    have hp : p = 0 := by nlinarith [cmp a, sq_nonneg p]
    refine ⟨hp, ?_⟩
    intro b _
    simpa [hp] using cmp b
  · rintro ⟨rfl,h⟩
    rintro ⟨b,q⟩ _
    have hb : potential φ θ a ≤ potential φ θ b := h (mem_univ b)
    have ht : 0 ≤ q ^ 2 / 2 := by positivity
    change (0 : ℝ) ^ 2 / 2 + potential φ θ a ≤ q ^ 2 / 2 + potential φ θ b
    simpa using add_le_add ht hb

theorem satisfies {V : Theory.YukawaSpectrum.Mat 3} (h : cpQuartet V) (φ : ℝ) :
    strongCP V φ (potential φ) := by
  refine ⟨h,fun θ => ⟨⟨-(θ + φ), ?_⟩,fun a => (minimizes_iff φ θ a).mp⟩⟩
  exact (minimizes_iff _ _ _).mpr ⟨0,by simp⟩

theorem model_exists :
    ∃ u d : Sector 3, u.Y.det ≠ 0 ∧ d.Y.det ≠ 0 ∧
      strongCP (mixing u.bases d.bases) (Complex.arg (u.Y * d.Y).det)
        (potential (Complex.arg (u.Y * d.Y).det)) := by
  obtain ⟨u,hu⟩ := arbitrary_left (U := (1 : Theory.YukawaSpectrum.Mat 3)) (by simp)
  obtain ⟨d,hd⟩ := arbitrary_left Theory.QuarkPhase.physical.1
  refine ⟨u,d,u.nonsingular,d.nonsingular,satisfies ?_ _⟩
  rw [mixing, hu, hd, Matrix.conjTranspose_one, one_mul]
  exact example_violates

/-- The same matrices determine both the vacuum test and the phase in
the complete Hamiltonian flow. Every global minimum is stationary. -/
theorem dynamic_model :
    ∃ u d : Sector 3, u.Y.det ≠ 0 ∧ d.Y.det ≠ 0 ∧
      let φ := Complex.arg (u.Y * d.Y).det
      strongCP (mixing u.bases d.bases) φ (potential φ) ∧
      ∀ θ : ℝ, (∀ x, ∃! y, ThetaRotor.Motion (θ + φ) x y ∧
        (∀ t, hamiltonian φ θ (y t) = hamiltonian φ θ x) ∧
        (x.2 ≠ 0 → ∃ t, (y t).1 ≠ x.1)) ∧
      ∀ a p, IsMinOn (hamiltonian φ θ) univ (a,p) →
        ThetaRotor.Motion (θ + φ) (a,p) (fun _ => (a,p)) ∧
        ∃ k : ℤ, θ + φ + a = 2 * Real.pi * k := by
  obtain ⟨u,d,hu,hd,h⟩ := model_exists
  let φ := Complex.arg (u.Y * d.Y).det
  refine ⟨u,d,hu,hd,h,fun θ => ⟨fun x => ?_,fun a p l => ?_⟩⟩
  · obtain ⟨y,hy,uniq⟩ := ThetaRotor.complete (θ + φ) x
    exact ⟨y,⟨hy,ThetaRotor.conserved hy,ThetaRotor.moving hy⟩,
      fun z hz => uniq z hz.1⟩
  obtain ⟨rfl,k,hk⟩ := (vacuum_iff φ θ a p).mp l
  refine ⟨ThetaRotor.fixed ?_,k,hk⟩
  exact (Real.cos_eq_one_iff _).mpr ⟨k,(mul_comm _ _).trans hk.symm⟩

#print axioms dynamic_model
#print axioms phase_periodic
#print axioms vacuum_iff
#print axioms model_exists
end
end StrongCPExample
