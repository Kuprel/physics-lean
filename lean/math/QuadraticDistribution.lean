import math.QuadraticMixture
import math.PacketQuadrature

/-!
# Continuous distributions of bilocal insertions

Only the packet vectors need be continuous in space and time. A single
pointwise size bound controls all positive probability quadratures.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators WordWeights Galerkin MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {H I K Y : Type} [TopologicalSpace Y] [NormedAddCommGroup H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : ℂ} {x : I → H} {f : Prep I → K}

structure Density (x : I → H) (Y : Type) [TopologicalSpace Y] where
  legs : ℝ → Y → Fin 2 → I
  amplitude : ℝ → Y → ℂ
  continuous_legs : ∀ i, Continuous (fun z : ℝ × Y => x (legs z.1 z.2 i))
  continuous_amplitude : Continuous (fun z : ℝ × Y => amplitude z.1 z.2)
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ s y, 2 * ‖amplitude s y‖ * cost x (legs s y) ≤ C

variable (F : Density x Y) [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  (P : SimpleFunc Y Y)

theorem Density.size_le {C : ℝ} (b : ∀ s y,
    2 * ‖F.amplitude s y‖ * cost x (F.legs s y) ≤ C) (s : ℝ) :
    size (fun i : P.range => F.legs s i.val)
      (fun i => (PacketQuadrature.weight μ P i : ℂ) * F.amplitude s i.val) x ≤ C := by
  unfold size
  calc
    _ ≤ ∑ i, PacketQuadrature.weight μ P i * C := by
      refine Finset.sum_le_sum fun i _ => ?_
      have a := PacketQuadrature.positive μ P i
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (b s i.val) a)
      ring
    _ = C := by rw [← Finset.sum_mul,PacketQuadrature.normalized,one_mul]

def Density.sample : Path x P.range where
  legs s i := F.legs s i.val
  amplitude s i := (PacketQuadrature.weight μ P i : ℂ) * F.amplitude s i.val
  continuous_legs i j := (F.continuous_legs j).comp (continuous_id.prodMk continuous_const)
  continuous_amplitude i :=
    continuous_const.mul (F.continuous_amplitude.comp (continuous_id.prodMk continuous_const))
  bounded := by
    obtain ⟨C,_,b⟩ := F.bounded
    exact ⟨C,F.size_le μ P b⟩

variable [InnerProductSpace ℂ H] (m : Model t x f)

theorem Model.samples_mixed (R : ℕ → SimpleFunc Y Y) :
    Mixed (fun i => m.test (F.sample μ (R i))) := by
  obtain ⟨C,c,b⟩ := F.bounded
  exact m.mixture (Λ := fun i => (R i).range) (fun i => F.sample μ (R i)) c
    fun i => F.size_le μ (R i) b

end
end Theory.QuadraticWords
