import math.JointShellTransfer

/-!
# Low invariant mass at intermediate energy

On energies from two to three and mass at most L ≤ 1, twice L² times
energy squared wins over (3 + 2L²) times mass squared. Their difference
is at least 3L². This estimate includes invariant mass zero.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {t L : ℝ} {V : Set (ℝ × ℝ)}

variable {B : Set ℝ} {D : Data X}

def gate (B : Set ℝ) := B ×ˢ Ioc (2:ℝ) 3

theorem measurable_gate (b : MeasurableSet B) : MeasurableSet (gate B) :=
  b.prod measurableSet_Ioc

def Data.atGate (D : Data X) := window D.pairs (Ioc 2 3)

def Data.region (D : Data X) (B : Set ℝ) :=
  (fun z => (D.mass z,D.E z)) ⁻¹' gate B

theorem Data.measurable_region (D : Data X) (b : MeasurableSet B) :
    MeasurableSet (D.region B) :=
  (D.mass_meas.prodMk D.energy) (measurable_gate b)

theorem Data.gate_finite (D : Data X) : IsFiniteMeasure D.atGate := by
  let := D.pairs_supported.finite
  unfold Data.atGate window
  infer_instance

theorem Data.gate_value (D : Data X) (b : MeasurableSet B) :
    D.atGate.real B = D.law.real (D.region B) := by
  rw [Data.atGate,Measure.real,window_apply _ _ b,Data.pairs,
    Measure.map_apply (D.mass_meas.prodMk D.energy) (b.prod measurableSet_Ioc)]
  rfl

theorem Data.gate_const (D : Data X) (b : MeasurableSet B) (r : ℝ) :
    r*D.atGate.real B = ∫ _z in D.region B, r ∂D.law := by
  rw [D.gate_value b,setIntegral_const,smul_eq_mul,mul_comm]

theorem in_cut (D : Data X) (b : MeasurableSet B) (u : B ⊆ Iic L) :
    ∀ᵐ z ∂D.law.restrict (D.region B), 0 ≤ D.mass z ∧ D.mass z ≤ L ∧ D.E z ∈ Ioc 2 3 := by
  filter_upwards [ae_restrict_mem (D.measurable_region b)] with z h
  exact ⟨sqrt_nonneg _,u h.1,h.2⟩

theorem stress_side (D : Data X) (b : MeasurableSet B) (u : B ⊆ Iic L) :
    (massTerm D (3*L^4) (by positivity)).distribution.real (gate B) ≤
      3*L^6 * D.atGate.real B := by
  let := D.finite
  have i := (massTerm D (3*L^4) (by positivity)).density_finite
  rw [Term.integrated _ (measurable_gate b),D.gate_const b]
  change Integrable (fun z => 3*L^4 * (D.mass z^2 * exp (-D.E z))) D.law at i
  simp only [massTerm,Term.density,Data.region]
  refine integral_mono_ae i.integrableOn (integrable_const _) ?_
  filter_upwards [in_cut D b u] with z h
  have p := h.1.trans h.2.1
  have q : exp (-D.E z) ≤ 1 := exp_le_one_iff.mpr (by linarith [h.2.2.1])
  calc
    _ ≤ 3*L^4*(L^2*1) := by gcongr <;> first | exact h.1 | exact h.2.1
    _ = _ := by ring

theorem trace_side (D : Data X) (b : MeasurableSet B) (u : B ⊆ Iic L) (a : L ≤ 1) :
    (massTerm D (3+2*L^2) (by positivity)).distribution.real (gate B) +
      3*L^2*exp (-3) * D.atGate.real B ≤
    (timeTerm D (2*L^2) (by positivity)).distribution.real (gate B) := by
  let := D.finite
  have i := (massTerm D (3+2*L^2) (by positivity)).density_finite
  have j := (timeTerm D (2*L^2) (by positivity)).density_finite
  rw [Term.integrated _ (measurable_gate b),Term.integrated _ (measurable_gate b),D.gate_const b]
  change Integrable (fun z => (3+2*L^2)*(D.mass z^2 * exp (-D.E z))) D.law at i
  change Integrable (fun z => 2*L^2*(D.E z^2 * exp (-D.E z))) D.law at j
  simp only [massTerm,timeTerm,Term.density,Data.region]
  rw [← integral_add i.integrableOn (integrable_const _)]
  refine integral_mono_ae (i.integrableOn.add (integrable_const _)) j.integrableOn ?_
  filter_upwards [in_cut D b u] with z h
  have p := h.1.trans h.2.1
  have l := pow_le_pow_left₀ h.1 h.2.1 2
  have k : 3+2*L^2 ≤ (5:ℝ) := by nlinarith [pow_le_one₀ p a (n:=2)]
  have r : 4 ≤ D.E z ^ 2 := by nlinarith [h.2.2.1]
  have v := exp_le_exp.mpr (neg_le_neg h.2.2.2)
  calc
    _ ≤ 5*(L^2 * exp (-D.E z)) + 3*L^2 * exp (-D.E z) := by gcongr
    _ = 2*L^2*(4*exp (-D.E z)) := by ring
    _ ≤ _ := by gcongr

end
end Theory.JointShell
