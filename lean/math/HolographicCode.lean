import math.ComplementRecovery

/-!
# Boundary reconstruction and the inaccessible region

An arbitrary isometry embeds a finite logical system in a bipartite
boundary. Recoverability on B is equivalent to the channel to A
being constant on states. We test it on all matrix units, including
coherences, to make its meaning on entangled inputs explicit.
-/

namespace Theory.HolographicCode
noncomputable section
open Matrix Composite QuantumChannels QuantumCode ComplementRecovery Universal
open scoped ComplexOrder Kronecker

variable {K A B : Type*} [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {V : Matrix (A × B) K ℂ}

def kept (V : Matrix (A × B) K ℂ) (ρ : Matrix K K ℂ) := ptraceA (V * ρ * Vᴴ)
def lost (V : Matrix (A × B) K ℂ) (ρ : Matrix K K ℂ) := ptraceB (V * ρ * Vᴴ)

/-- A fixed marginal for all inputs, extended linearly. -/
def Private (V : Matrix (A × B) K ℂ) (τ : Matrix A A ℂ) :=
  ∀ ρ, lost V ρ = ρ.trace • τ

omit [DecidableEq B] [DecidableEq A] in
theorem lost_trace (hv : Vᴴ * V = 1) (ρ : Matrix K K ℂ) :
    (lost V ρ).trace = ρ.trace := by
  rw [lost,ptraceB_trace,trace_mul_cycle,hv,Matrix.one_mul]

omit [DecidableEq B] [DecidableEq A] in
theorem kept_trace (hv : Vᴴ * V = 1) (ρ : Matrix K K ℂ) :
    (kept V ρ).trace = ρ.trace := by
  rw [kept,ptraceA_trace,trace_mul_cycle,hv,Matrix.one_mul]

omit [DecidableEq K] [DecidableEq B] in
theorem kept_pos (V : Matrix (A × B) K ℂ) {ρ : Matrix K K ℂ} (hp : ρ.PosSemidef) :
    (kept V ρ).PosSemidef :=
  ptraceA_posSemidef (hp.mul_mul_conjTranspose_same V)

omit [DecidableEq K] [DecidableEq A] in
theorem lost_pos (V : Matrix (A × B) K ℂ) {ρ : Matrix K K ℂ} (hp : ρ.PosSemidef) :
    (lost V ρ).PosSemidef :=
  ptraceB_posSemidef (hp.mul_mul_conjTranspose_same V)

omit [Fintype A] [DecidableEq K] [DecidableEq A] [DecidableEq B] in
theorem lost_entry (V : Matrix (A × B) K ℂ) (ρ : Matrix K K ℂ) (a b : A) :
    lost V ρ a b = ((block V b)ᴴ * block V a * ρ).trace := by
  rw [← trace_mul_cycle,lost,ptraceB_apply]
  rfl

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem lost_unit (V : Matrix (A × B) K ℂ) (i j : K) (a b : A) :
    lost V (single i j 1) a b = ((block V b)ᴴ * block V a) j i := by
  simp [lost_entry,trace_mul_single]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem private_iff {τ : Matrix A A ℂ} :
    Private V τ ↔ ∀ a b, (block V b)ᴴ * block V a = τ a b • (1 : Matrix K K ℂ) := by
  constructor
  · intro h a b
    ext j i
    rw [← lost_unit,h (single i j 1)]
    by_cases hij : i = j
    · subst j
      simp
    simp [trace_single_eq_of_ne,hij,Ne.symm hij]
  · intro h ρ
    ext a b
    rw [lost_entry,h,Matrix.smul_mul,Matrix.one_mul,trace_smul,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_comm]

variable [Nonempty K]

omit [DecidableEq A] in
theorem recovery (hv : Vᴴ * V = 1) :
    Recovers V ↔ ∃ τ, Private V τ := by
  rw [erasure hv,exact_iff]
  constructor
  · intro h
    choose c hc using h
    exact ⟨Matrix.of fun i j => c j i,private_iff.mpr (fun i j => hc j i)⟩
  rintro ⟨τ,h⟩ i j
  exact ⟨τ j i, private_iff.mp h j i⟩

omit [DecidableEq A] in
theorem wedge (hv : Vᴴ * V = 1) :
    Reconstructs V ↔ ∃ τ, Private V τ :=
  (criterion hv).symm.trans (recovery hv)

omit [Nonempty K] in
theorem relative (hv : Vᴴ * V = 1) (h : Recovers V) {ρ σ : Matrix K K ℂ}
    (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    RelativeEntropy.relativeEntropy (kept V ρ) (kept V σ) =
      RelativeEntropy.relativeEntropy ρ σ := by
  obtain ⟨R,hR,hr⟩ := h
  refine le_antisymm ?_ ?_
  · unfold kept
    rw [Stinespring.reduce,Stinespring.reduce V σ]
    exact kraus_data_processing (complete hv) hp hq
  · have h := data_processing hR (kept_pos V hp) (kept_pos V hq)
    unfold kept at *
    rwa [hr,hr] at h

end
end Theory.HolographicCode
