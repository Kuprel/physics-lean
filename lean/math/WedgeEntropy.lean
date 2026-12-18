import math.ArakiEntropy
import math.NullSlab

/-!
# Vacuum subtraction and the wedge size–energy inequality

The right algebra is M'. The relative modular law lives on the right.
Use the continuum definition of the entropy difference via relative
entropy. At finite cutoff it agrees with the difference of von Neumann
entropies. No individual continuum entropy is assigned a finite value.
-/
namespace Theory.WedgeEntropy
noncomputable section
open RelativeGraph CutEntropy MeasureTheory Real Filter Topology
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {a x : H}

def araki (M : VonNeumannAlgebra H) (a x : H) :=
  ∫ p, p ∂Araki.law M.commutant x a

def subtracted (M : VonNeumannAlgebra H) (a x : H) (K : ℝ) :=
  K - araki M a x

/-- Relative entropy positivity via the identity vector orthogonal to
the relative Tomita graph. The excited vector need not be cyclic. -/
theorem positive (cyc : Cyclic M.toStarSubalgebra a) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (hi : Integrable (fun p => p) (Araki.law M.commutant x a)) :
    0 ≤ araki M a x := by
  have h := Araki.logarithm cyc ha hx
  unfold araki
  rw [← h.2 (h.1.mpr hi)]
  let G := system (fun _ : ℝ => M.toStarSubalgebra) monotone_const a ha
    (fun _ => cyc) (ψ := fun _ : Unit => x) continuous_const (fun _ => hx)
  exact integral_nonneg (fun r => G.nonneg () 0 r)

theorem bound (cyc : Cyclic M.toStarSubalgebra a) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (hi : Integrable (fun p => p) (Araki.law M.commutant x a)) (K : ℝ) :
    subtracted M a x K ≤ K := sub_le_self _ (positive cyc ha hx hi)

/-- Compatibility with independently regulated entropy differences when
both modular and relative readings converge. -/
theorem regulators {ι : Type*} {l : Filter ι} {R : ι → NullSlab.Cutoff} {K : ℝ}
    (hK : Tendsto (fun i => (R i).modular) l (𝓝 K))
    (hD : Tendsto (fun i => (RelativeEntropy.relativeEntropy (R i).ρ (R i).σ).toReal)
      l (𝓝 (araki M a x))) :
    Tendsto (fun i => (R i).entropy) l (𝓝 (subtracted M a x K)) := by
  refine (hK.sub hD).congr fun i => ?_
  rw [(R i).identity,EReal.toReal_coe,sub_sub_cancel]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d ρ : X → ℝ} {R ℏ c : ℝ}

/-- d measures distance from the edge on the time-zero slice. -/
def boost (μ : Measure X) (d ρ : X → ℝ) (ℏ c : ℝ) :=
  2*π/(ℏ*c) * ∫ z, d z * ρ z ∂μ

theorem moment (hh : 0 < ℏ) (hc : 0 < c) (hd : Measurable d)
    (hf : Integrable ρ μ) (hn : ∀ᵐ z ∂μ, 0 ≤ ρ z)
    (hs : ∀ᵐ z ∂μ, ρ z ≠ 0 → 0 ≤ d z ∧ d z ≤ R) :
    Integrable (fun z => d z * ρ z) μ ∧
    boost μ d ρ ℏ c ≤ 2*π*R*(∫ z, ρ z ∂μ)/(ℏ*c) := by
  have h : ∀ᵐ z ∂μ, ‖d z * ρ z‖ ≤ R * ρ z := by
    filter_upwards [hn,hs] with z hz h
    by_cases he : ρ z = 0
    · simp [he]
    rw [Real.norm_of_nonneg (mul_nonneg (h he).1 hz)]
    exact mul_le_mul_of_nonneg_right (h he).2 hz
  have hi : Integrable (fun z => d z * ρ z) μ :=
    (hf.const_mul R).mono' (hd.aestronglyMeasurable.mul hf.aestronglyMeasurable) h
  refine ⟨hi,?_⟩
  have hu := integral_mono_ae hi (hf.const_mul R)
    (h.mono fun z hz => (le_abs_self _).trans hz)
  rw [integral_const_mul] at hu
  exact (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*π/(ℏ*c) by positivity)).trans_eq (by ring)

/-- The size bound applies only to nonnegative vacuum-subtracted density.
No sign assumption is used in the first inequality. -/
theorem size_energy (cyc : Cyclic M.toStarSubalgebra a) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (hi : Integrable (fun p => p) (Araki.law M.commutant x a))
    (hh : 0 < ℏ) (hc : 0 < c) (hd : Measurable d)
    (hf : Integrable ρ μ) (hn : ∀ᵐ z ∂μ, 0 ≤ ρ z)
    (hs : ∀ᵐ z ∂μ, ρ z ≠ 0 → 0 ≤ d z ∧ d z ≤ R) :
    subtracted M a x (boost μ d ρ ℏ c) ≤ boost μ d ρ ℏ c ∧
    subtracted M a x (boost μ d ρ ℏ c) ≤ 2*π*R*(∫ z, ρ z ∂μ)/(ℏ*c) := by
  have h := bound cyc ha hx hi (boost μ d ρ ℏ c)
  exact ⟨h,h.trans (moment hh hc hd hf hn hs).2⟩

end
end Theory.WedgeEntropy
