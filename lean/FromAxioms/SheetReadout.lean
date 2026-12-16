import FromAxioms.NullSlab
import FromAxioms.Holevo

/-!
# Finite readout on a light sheet

A measurement can have more outcomes than the message alphabet. The
decoding error is the joint probability of guessing the wrong message.
All logarithms are natural. The first result uses the information budget
directly. The second obtains that budget for a channel followed by a POVM
on a regulated null slab.
-/

namespace FromAxioms.NullSlab
noncomputable section
open Real Filter MeasureTheory Set Topology
open Fano Holevo QuantumChannels Shannon Matrix
open scoped ComplexOrder

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {P : X → Y → ℝ} {G ℏ ΔA : ℝ}

/-- Fano's sharp error term and the rounded zero-error record count. -/
theorem conditional_area_bound [DecidableEq X] (hw : 2 ≤ Fintype.card X)
    (hp : ∀ i y, 0 ≤ P i y) (ht : ∀ i, ∑ y, P i y = 1)
    (hi : information (uniform X) P ≤ ΔA/(4*G*ℏ)) (guess : Y → X) :
    let ε := error (uniform X) P guess
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ)-1) ≤ ΔA/(4*G*ℏ) ∧
    (ε = 0 → Fintype.card X ≤ ⌊exp (ΔA/(4*G*ℏ))⌋₊) := by
  refine ⟨(fano hw hp ht guess).trans hi,?_⟩
  intro hz
  have hw' : 0 < Fintype.card X := by omega
  have he := perfect_readout hw' hp ht guess hz
  exact Nat.le_floor ((log_le_iff_le_exp (by positivity)).mp (he.symm.le.trans hi))

/-- A finite encoding, a channel through the sheet, and a measurement on
the output. The mean state is exactly the one in the slab inequality.
The average output entropy of the individual messages must be at least
the vacuum entropy to use that inequality as an information budget. -/
structure Crossing (X Y : Type*) [Fintype X] [Fintype Y] (R : Cutoff) where
  n : ℕ
  encode : X → Matrix (Fin n) (Fin n) ℂ
  state : ∀ i, (encode i).PosSemidef
  norm : ∀ i, (encode i).trace = 1
  send : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin R.dim) (Fin R.dim) ℂ
  channel : IsChannel send
  E : Y → Matrix (Fin R.dim) (Fin R.dim) ℂ
  effect : ∀ y, (E y).PosSemidef
  complete : ∑ y, E y = 1
  mean : average (uniform X) (fun i => send (encode i)) = R.ρ
  reference : vonNeumann 1 R.σ ≤ ∑ i, uniform X i * vonNeumann 1 (send (encode i))

namespace Crossing

variable {R : Cutoff} (C : Crossing X Y R)

def odds (i : X) := readout C.E (C.send (C.encode i))

theorem positive (i : X) : (C.send (C.encode i)).PosSemidef := by
  obtain ⟨K,_,he⟩ := C.channel.kraus
  rw [he]
  exact evolve_pos K (C.state i)

theorem distribution (i : X) : (∀ y, 0 ≤ C.odds i y) ∧ ∑ y, C.odds i y = 1 :=
  measurement_odds _ (C.positive i) ((C.channel.tp _).trans (C.norm i)) C.E C.effect C.complete

theorem readout_le : information (uniform X) C.odds ≤ R.entropy := by
  classical
  refine (holevo uniform_nonneg C.positive C.effect C.complete).trans ?_
  unfold chi Cutoff.entropy
  rw [C.mean]
  exact sub_le_sub_left C.reference _

end Crossing


variable {ι : Type*} {l : Filter ι} [l.NeBot] {R : ι → Cutoff}
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {B : Z → Pencil} {S : ℝ}

/-- Zero-probability outputs cause no singularity in the limit. -/
theorem continuous_information (p : X → ℝ) :
    Continuous (information p : (X → Y → ℝ) → ℝ) := by
  have h : Continuous (shannon 1 : (Y → ℝ) → ℝ) := by
    unfold shannon
    apply continuous_const.mul
    exact continuous_finsetSum _ fun y _ => continuous_mul_log.comp (continuous_apply y)
  unfold information
  refine (h.comp ?_).sub (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (h.comp (continuous_apply i)))
  unfold output
  fun_prop

/-- The readouts are allowed to change with the regulator. Pointwise
convergence on the finite input and output alphabets is enough. -/
theorem crossing_bound [DecidableEq X] (hw : 2 ≤ Fintype.card X)
    (hg : 0 < G) (hh : 0 < ℏ) (sheet : Sheet G ℏ μ B)
    (C : ∀ i, Crossing X Y (R i))
    (ho : ∀ x y, Tendsto (fun i => (C i).odds x y) l (𝓝 (P x y)))
    (hs : Tendsto (fun i => (R i).entropy) l (𝓝 S))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 (energy ℏ μ B))) (guess : Y → X) :
    let ε := error (uniform X) P guess
    let a := (area μ B 0 - area μ B 1)/(4*G*ℏ)
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ)-1) ≤ a ∧
    (ε = 0 → Fintype.card X ≤ ⌊exp a⌋₊) := by
  have hp : Tendsto (fun i => (C i).odds) l (𝓝 P) :=
    tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (ho x)
  have hi : information (uniform X) P ≤ S :=
    le_of_tendsto_of_tendsto (((continuous_information (uniform X)).tendsto P).comp hp)
      hs (Eventually.of_forall fun i => (C i).readout_le)
  obtain ⟨h₁,h₂⟩ := covariant_entropy_bound hg hh sheet hs hk
  refine conditional_area_bound hw ?_ ?_ (hi.trans (h₁.trans h₂)) guess
  · exact fun x y => ge_of_tendsto (ho x y)
      (Eventually.of_forall fun i => ((C i).distribution x).1 y)
  · intro x
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun y _ => ho x y)
      (tendsto_const_nhds.congr (fun i => ((C i).distribution x).2.symm))


end
end FromAxioms.NullSlab
