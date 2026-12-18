import math.HolographicArea
import math.ChannelRigidity
import math.PetzMarkov

/-!
# Reconstruction from boundary entropies alone

No decoder is assumed. The entropy on A need only be a function of
the X state plus an affine function of the full input. This suffices
to reconstruct Y on B. With the complementary condition as well, both
entropy laws reduce to a common constant offset for a factor code.
-/
namespace Theory.HolographicCode
noncomputable section
open Matrix Composite QuantumCode QuantumChannels TraceDistance ChannelRigidity Shannon
open scoped ComplexOrder Kronecker

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {V : Matrix (A × B) (X × Y) ℂ} {ρ σ : Matrix (X × Y) (X × Y) ℂ}

def reduced (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq X] :=
  operation (Petz.forget (C := Y) X)

def output (V : Matrix (A × B) (X × Y) ℂ) :=
  operation (fun b : B => (Petz.forget A b * V : Matrix A (X × Y) ℂ))

theorem reduced_eq (ρ : Matrix (X × Y) (X × Y) ℂ) : reduced X Y ρ = ptraceB ρ :=
  Petz.forget_eq _

theorem reduced_channel : IsChannel (reduced X Y) := channel Petz.forget_sum

omit [DecidableEq X] [DecidableEq Y] in
theorem output_eq (V : Matrix (A × B) (X × Y) ℂ) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    output V ρ = lost V ρ := by
  rw [lost,← Petz.forget_eq]
  exact (composition _ V ρ).symm

theorem output_channel (hv : Vᴴ * V = 1) : IsChannel (output V) := by
  unfold output
  apply channel
  calc
    _ = Vᴴ * (∑ b : B, (Petz.forget A b)ᴴ * Petz.forget A b) * V := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      change (Petz.forget A b * V)ᴴ * (Petz.forget A b * V) = _
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = 1 := by rw [Petz.forget_sum,Matrix.mul_one,hv]

theorem stability (hv : Vᴴ * V = 1) {ε : ℝ} (f : Matrix X X ℂ → ℝ)
    {a : Matrix (X × Y) (X × Y) ℂ → ℝ} (ha : ChannelRigidity.Affine a)
    (law : ∀ T : Matrix (X × Y) (X × Y) ℂ, T.PosSemidef → T.trace = 1 →
       |vonNeumann 1 (lost V T) - (f (ptraceB T) + a T)| ≤ ε)
    (hp : ρ.PosSemidef) (tp : ρ.trace = 1) (hq : σ.PosSemidef) (tq : σ.trace = 1)
    (e : ptraceB ρ = ptraceB σ) :
    (distance (lost_pos V hp) (lost_pos V hq))^2 ≤ 4 * ε := by
  have h := stable (F := reduced X Y) f ha (output_channel hv)
    (ε := ε) (fun T ht tt => by rw [output_eq,reduced_eq]; exact law T ht tt)
    hp tp hq tq (by rw [reduced_eq,reduced_eq,e])
  generalize_proofs at h
  simp only [output_eq] at h
  exact h

variable [Nonempty X] [Nonempty Y]

theorem reconstruct (hv : Vᴴ * V = 1) (f : Matrix X X ℂ → ℝ)
    {a : Matrix (X × Y) (X × Y) ℂ → ℝ} (ha : ChannelRigidity.Affine a)
    (law : ∀ T : Matrix (X × Y) (X × Y) ℂ, T.PosSemidef → T.trace = 1 →
       vonNeumann 1 (lost V T) = f (ptraceB T) + a T) : Represents V := by
  apply (privacy_iff hv).mpr
  intro P Q h
  rw [← output_eq,← output_eq]
  exact rigid f ha (reduced_channel (X := X) (Y := Y)) (output_channel hv)
    (fun T ht tt => by rw [output_eq,reduced_eq]; exact law T ht tt)
    (by rw [reduced_eq,reduced_eq,h])

/-- Just the entropy of the opposite boundary, for all mixed inputs,
can detect the entire reconstructible subsystem. -/
theorem entropy_iff (hv : Vᴴ * V = 1) :
    Represents V ↔ ∃ f : Matrix X X ℂ → ℝ,
      ∀ T : Matrix (X × Y) (X × Y) ℂ, T.PosSemidef → T.trace = 1 →
        vonNeumann 1 (lost V T) = f (ptraceB T) := by
  constructor
  · intro h
    refine ⟨fun M => vonNeumann 1 (lost V (M ⊗ₖ flat Y)),fun T _ _ => ?_⟩
    exact congrArg (vonNeumann 1) ((privacy_iff hv).mp h _ _
      (by rw [ptraceB_kronecker,flat_trace,one_smul]))
  rintro ⟨f,h⟩
  exact reconstruct hv f (constant 0) fun T ht tt => by rw [h T ht tt,add_zero]

/-- Each boundary entropy equals its logical entropy plus the same
affine term. The term is not specified ahead of time. -/
def Formula (V : Matrix (A × B) (X × Y) ℂ) (a : Matrix (X × Y) (X × Y) ℂ → ℝ) : Prop :=
  ∀ T : Matrix (X × Y) (X × Y) ℂ, T.PosSemidef → T.trace = 1 →
    vonNeumann 1 (lost V T) = vonNeumann 1 (ptraceB T) + a T ∧
    vonNeumann 1 (kept V T) = vonNeumann 1 (ptraceA T) + a T

theorem from_formula (hv : Vᴴ * V = 1) {a : Matrix (X × Y) (X × Y) ℂ → ℝ}
    (ha : ChannelRigidity.Affine a) (law : Formula V a) : Complementary V := by
  have h : ChannelRigidity.Affine (fun T => a (exchange T)) := fun P Q => ha (exchange P) (exchange Q)
  refine ⟨hv,reconstruct (exchange_iso hv) (vonNeumann 1) h ?_,
    reconstruct hv (vonNeumann 1) ha (fun T ht tt => (law T ht tt).1)⟩
  intro T ht tt
  have t : (exchange T).trace = 1 := (ptraceA_trace _).symm.trans ((ptraceB_trace T).trans tt)
  have e := (law (exchange T) (ht.submatrix _) t).2
  rw [← exchange_lost,exchange_twice] at e
  exact e

theorem complementary_iff (hv : Vᴴ * V = 1) :
    Complementary V ↔ ∃ a, ChannelRigidity.Affine a ∧ Formula V a := by
  constructor
  · exact fun h => ⟨_,constant (areaTerm V),fun _ hp ht => h.both hp ht⟩
  rintro ⟨a,ha,law⟩
  exact from_formula hv ha law

theorem unique_correction (hv : Vᴴ * V = 1) {a : Matrix (X × Y) (X × Y) ℂ → ℝ}
    (ha : ChannelRigidity.Affine a) (law : Formula V a)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) : a ρ = areaTerm V :=
  add_left_cancel ((law ρ hp ht).2.symm.trans ((from_formula hv ha law).formula hp ht))

end
end Theory.HolographicCode
