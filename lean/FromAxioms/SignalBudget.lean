import FromAxioms.SheetReadout

/-!
# What an area measurement can bound

Keep the mean of the *individual* vacuum-subtracted entropies, as
in Bousso, arXiv:1611.05821, eq. (19). Work with an ensemble on the
slab, so every measurement acts there. No entropy inequality is
assumed of the codewords. Unital encoding on the slab suffices for
the area-only statement, by data processing against the identity.
-/
namespace FromAxioms.NullSlab
noncomputable section
open Real Filter MeasureTheory Set Topology
open Fano Holevo QuantumChannels Shannon Matrix RelativeEntropy
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}

theorem identity_reference (h : ρ.PosSemidef) :
    relativeEntropy ρ 1 = ↑(-vonNeumann 1 ρ) := by
  have hs : Supported ρ 1 := (supported_iff_kernel h Matrix.PosSemidef.one).mpr
    (fun v hv => by rw [one_mulVec] at hv; simp [hv])
  rw [of_support hs]
  simp [cfc_apply_one,vonNeumann]

theorem unital_entropy {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hc : IsChannel Φ) (hu : Φ 1 = 1) (h : ρ.PosSemidef) :
    vonNeumann 1 ρ ≤ vonNeumann 1 (Φ ρ) := by
  have hp : (Φ ρ).PosSemidef := by
    obtain ⟨K,_,he⟩ := hc.kraus
    rw [he]
    exact evolve_pos K h
  have hi := data_processing hc h Matrix.PosSemidef.one
  rwa [hu,identity_reference hp,identity_reference h,EReal.coe_le_coe_iff,
    neg_le_neg_iff] at hi

structure Signals (X Y : Type*) [Fintype X] [Fintype Y] (R : Cutoff) where
  state : X → Matrix (Fin R.dim) (Fin R.dim) ℂ
  positive : ∀ x, (state x).PosSemidef
  unitTrace : ∀ x, (state x).trace = 1
  mean : average (uniform X) state = R.ρ
  E : Y → Matrix (Fin R.dim) (Fin R.dim) ℂ
  effect : ∀ y, (E y).PosSemidef
  complete : ∑ y, E y = 1

namespace Signals
variable {X Y : Type*} [Fintype X] [Fintype Y] {R : Cutoff} (C : Signals X Y R)

def odds (x : X) := readout C.E (C.state x)
def shift := ∑ x, uniform X x * (vonNeumann 1 (C.state x) - vonNeumann 1 R.σ)

theorem distribution (x : X) : (∀ y, 0 ≤ C.odds x y) ∧ ∑ y, C.odds x y = 1 :=
  measurement_odds _ (C.positive x) (C.unitTrace x) C.E C.effect C.complete

theorem budget (hw : 0 < Fintype.card X) :
    information (uniform X) C.odds + C.shift ≤ R.modular := by
  classical
  have hi : information (uniform X) C.odds ≤ chi (uniform X) C.state :=
    holevo uniform_nonneg C.positive C.effect C.complete
  rw [chi,C.mean] at hi
  apply le_trans _ R.bound
  simp only [Cutoff.entropy,shift,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    uniform_sum hw,one_mul]
  linarith

def Unital : Prop := ∀ x, ∃ Φ : Matrix (Fin R.dim) (Fin R.dim) ℂ →ₗ[ℂ]
    Matrix (Fin R.dim) (Fin R.dim) ℂ, IsChannel Φ ∧ Φ 1 = 1 ∧ Φ R.σ = C.state x

theorem shift_nonneg (hu : C.Unital) : 0 ≤ C.shift := by
  refine Finset.sum_nonneg (fun x _ => mul_nonneg (uniform_nonneg x) (sub_nonneg.mpr ?_))
  obtain ⟨Φ,hc,he,hs⟩ := hu x
  rw [← hs]
  exact unital_entropy hc he R.vacuum

end Signals


variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
  {ι : Type*} {l : Filter ι} [l.NeBot] {R : ι → Cutoff}
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {B : Z → Pencil}
  {G ℏ : ℝ} {P : X → Y → ℝ}

/-- The lower estimate on the individual entropy shifts can depend on
the regulator. Only its limit and the modular energy need to converge. -/
theorem corrected_readout (hw : 2 ≤ Fintype.card X)
    (hg : 0 < G) (hh : 0 < ℏ) (sheet : Sheet G ℏ μ B)
    (C : ∀ i, Signals X Y (R i))
    (ho : ∀ x y, Tendsto (fun i => (C i).odds x y) l (𝓝 (P x y)))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 (energy ℏ μ B)))
    {d : ι → ℝ} {s : ℝ} (hd : ∀ᶠ i in l, d i ≤ (C i).shift)
    (hs : Tendsto d l (𝓝 s)) (guess : Y → X) :
    let ε := error (uniform X) P guess
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ)-1) ≤
      information (uniform X) P ∧
    information (uniform X) P ≤ (area μ B 0 - area μ B 1)/(4*G*ℏ) - s := by
  have hp : Tendsto (fun i => (C i).odds) l (𝓝 P) :=
    tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (ho x)
  have hi : information (uniform X) P + s ≤ energy ℏ μ B := by
    refine le_of_tendsto_of_tendsto
      ((((continuous_information (uniform X)).tendsto P).comp hp).add hs) hk ?_
    filter_upwards [hd] with i hi
    exact (add_le_add le_rfl hi).trans ((C i).budget (by omega))
  refine ⟨fano hw ?_ ?_ guess,le_sub_iff_add_le.mpr (hi.trans (sheet.bound hg hh))⟩
  · exact fun x y => ge_of_tendsto (ho x y)
      (Eventually.of_forall fun i => ((C i).distribution x).1 y)
  · intro x
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun y _ => ho x y)
      (tendsto_const_nhds.congr (fun i => ((C i).distribution x).2.symm))

/-- Preparations by local unital channels on the vacuum, including
unitary codes. No lower bound on signal entropy appears in the inputs. -/
theorem unital_readout (hw : 2 ≤ Fintype.card X)
    (hg : 0 < G) (hh : 0 < ℏ) (sheet : Sheet G ℏ μ B)
    (C : ∀ i, Signals X Y (R i)) (hu : ∀ i, (C i).Unital)
    (ho : ∀ x y, Tendsto (fun i => (C i).odds x y) l (𝓝 (P x y)))
    (hk : Tendsto (fun i => (R i).modular) l (𝓝 (energy ℏ μ B))) (guess : Y → X) :
    let ε := error (uniform X) P guess
    log (Fintype.card X) - binEntropy ε - ε * log ((Fintype.card X : ℝ)-1) ≤
      information (uniform X) P ∧
    information (uniform X) P ≤ (area μ B 0 - area μ B 1)/(4*G*ℏ) := by
  simpa only [sub_zero] using corrected_readout hw hg hh sheet C ho hk
    (d := fun _ => 0) (Eventually.of_forall fun i => (C i).shift_nonneg (hu i))
    tendsto_const_nhds guess

end
end FromAxioms.NullSlab
