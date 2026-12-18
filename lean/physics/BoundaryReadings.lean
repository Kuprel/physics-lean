import math.BoundaryCutoffs
import physics.ExperimentalConditions
import physics.HorizonCalibration

namespace Theory
noncomputable section
open Filter Topology Real ModularSpectrum ExperimentalConditions

open BoundaryReadings

namespace BoundaryReadings
variable {ι : Type*} {T : Data ι} {c : ℝ}

theorem shift (lab : CylinderExperiment c T) (i : ι) :
    T.left i = T.h i - c/24 ∧ T.right i = T.hbar i - c/24 := by
  have a := lab.leftResponse i
  have b := lab.rightResponse i
  rw [exponential] at a b
  exact ⟨a,b⟩

theorem response_at (lab : CylinderExperiment c T) (i : ι) (x : ℝ) :
    T.left i = stress c (T.h i) Real.exp x ∧ T.right i = stress c (T.hbar i) Real.exp x := by
  simpa only [exponential] using shift lab i

theorem energy_floor (lab : CylinderExperiment c T) (i : ι) :
    -c/24 ≤ T.left i ∧ -c/24 ≤ T.right i := by
  rw [(shift lab i).1,(shift lab i).2]
  constructor <;> linarith [lab.leftWeight i,lab.rightWeight i]

theorem cycle (lab : CylinderExperiment c T) {b d : ℂ}
    (hb : 0 < b.re) (hd : 0 < d.re) :
    trace T b d = trace T (swapCycle b) (swapCycle d) :=
  cycle_of_limit lab.cell
    (fun x y hx hy => (regularization_iff.mp (lab.regulate x y hx hy)).2) hb hd

theorem modular (lab : CylinderExperiment c T) {τ σ : ℂ}
    (ht : 0 < τ.im) (hs : σ.im < 0) :
    torus T τ σ = torus T (-1/τ) (-1/σ) :=
  modular_of_cycle (cycle lab) ht hs

theorem thermal (lab : CylinderExperiment c T) (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    partition T.left T.right b d = partition T.left T.right (dual b) (dual d) :=
  thermal_of_cycle (cycle lab) b d hb hd

/-- Nonvanishing follows from the agreement of the finite calculations. -/
theorem detected (lab : CylinderExperiment c T) :
    ¬ Tendsto (fun n => lattice n (T.W n) 1 1) atTop (𝓝 0) :=
  regulated_nonzero (lab.regulate 1 1 one_pos one_pos)

theorem finite (lab : CylinderExperiment c T) :
    ∀ b d, 0 < b → 0 < d → Summable (weight T.left T.right b d) :=
  fun b d hb hd => real_summable (lab.regulate b d hb hd)

theorem summable_trace (lab : CylinderExperiment c T) {b d : ℂ}
    (hb : 0 < b.re) (hd : 0 < d.re) :
    Summable fun i => Complex.exp (-b * (T.left i) - d * (T.right i)) :=
  summable_complex hb hd (finite lab)

theorem ground (lab : CylinderExperiment c T) : T.left T.vac = -c/24 ∧ T.right T.vac = -c/24 := by
  rw [lab.leftResponse T.vac,lab.rightResponse T.vac]
  exact shifted_ground (lab.leftWeight _) (lab.rightWeight _) lab.vacuum c

/-- Degenerate spectra are allowed. A single excited level is necessary
and sufficient for a strictly positive central charge. -/
theorem charge (lab : CylinderExperiment c T) : 0 < c ↔ ∃ i, 0 < T.h i + T.hbar i := by
  rw [charge_iff_excited T.vac (energy_floor lab) (ground lab) (finite lab) (thermal lab)]
  apply exists_congr
  intro i
  rw [(shift lab i).1,(shift lab i).2]
  constructor <;> intro h <;> linarith

def spectrum (lab : CylinderExperiment c T) (hc : 0 < c) : Spectrum ι c where
  p := T.left
  q := T.right
  positive := hc
  floor := energy_floor lab
  vac := T.vac
  ground := ground lab
  finite := finite lab
  modular := thermal lab

theorem modular_spectrum (lab : CylinderExperiment c T) :
    (∀ i, T.left i = T.h i - c/24 ∧ T.right i = T.hbar i - c/24) ∧
    (∀ τ σ : ℂ, 0 < τ.im → σ.im < 0 → torus T τ σ = torus T (-1/τ) (-1/σ)) ∧
    (∀ b d, 0 < b → 0 < d →
      partition T.left T.right b d = partition T.left T.right (dual b) (dual d)) ∧
    ((0 < c ∧ Infinite ι) ∨ (c = 0 ∧ ∀ i, T.left i = 0 ∧ T.right i = 0)) := by
  refine ⟨shift lab,fun _ _ => modular lab,thermal lab,?_⟩
  rcases central_charge T.vac (energy_floor lab) (finite lab) (thermal lab 1 1 one_pos one_pos)
    with pos|degenerate
  · exact Or.inl ⟨pos,HorizonCalibration.infinite (spectrum lab pos)⟩
  · exact Or.inr degenerate

open Holography BTZCount

def gravitationalSpectrum {L G : ℝ} (lab : CylinderExperiment (brownHenneaux L G) T)
    (hL : 0 < L) (hG : 0 < G) : Spectrum ι (brownHenneaux L G) :=
  spectrum lab (geometric_charge hL hG)

theorem horizon {L G p q : ℝ} (lab : CylinderExperiment (brownHenneaux L G) T)
    (hL : 0 < L) (hG : 0 < G) (hq : |q| ≤ p)
    (h : CardyCount.Large (gravitationalSpectrum lab hL hG) (plus L G p q) (minus L G p q)) :
    |log (states (gravitationalSpectrum lab hL hG) p q : ℝ) - BTZ.entropy G p| ≤
      remainder (gravitationalSpectrum lab hL hG) p q :=
  BTZCount.horizon (gravitationalSpectrum lab hL hG) hL hG hq h
end BoundaryReadings
end
end Theory
