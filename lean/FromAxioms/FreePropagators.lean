import FromAxioms.TimeOrdered
import FromAxioms.QEDScattering

/-!
# The spinor and photon boundary values

Work in energy at each fixed spatial momentum for which ω > 0.
An affine spinor numerator acts by multiplication on Schwartz tests.
The matrix contact equation below is an identity of distributions,
including tests whose supports meet either pole. For the photon we use
Feynman gauge with one index raised, as in QEDScattering.photon.
-/

namespace FromAxioms.FreePropagators
noncomputable section
open CausalPole QEDScattering Matrix MeasureTheory Filter Topology
open Soft (slash gam dot)
open scoped SchwartzMap

abbrev Space := Fin 3 → ℝ
def momentum (k : Space) (E : ℝ) : Four := ![E, k 0, k 1, k 2]
def Dispersion (ω m : ℝ) (k : Space) := ω^2 = (k 0)^2 + (k 1)^2 + (k 2)^2 + m^2

variable {ω m : ℝ} {k : Space}

theorem denominator (h : Dispersion ω m k) (E : ℝ) :
    dot (momentum k E) (momentum k E) + m^2 = ω^2 - E^2 := by
  rw [QED.dot_expand, show ω^2 = _ from h]
  simp [momentum]
  ring

def numerator (m : ℝ) (k : Space) (E : ℝ) : SpinMatrix :=
  slash gam (momentum k E) + (Complex.I * m) • 1

theorem slash_growth (k : Space) (i j : Fin 4) :
    Function.HasTemperateGrowth (fun E => slash gam (momentum k E) i j) := by
  have he (E : ℝ) : slash gam (momentum k E) i j =
      (E : ℂ) * gam 0 i j + (k 0 : ℂ) * gam 1 i j +
      (k 1 : ℂ) * gam 2 i j + (k 2 : ℂ) * gam 3 i j := by
    simp [slash, Fin.sum_univ_four, momentum, Complex.real_smul]
  simp_rw [he]
  open Function.HasTemperateGrowth in
    exact (((Function.Complex.hasTemperateGrowth_ofReal.mul (const _)).add
      (const _)).add (const _)).add (const _)

theorem numerator_growth (m : ℝ) (k : Space) (i j : Fin 4) :
    Function.HasTemperateGrowth (fun E => numerator m k E i j) :=
  (slash_growth k i j).add (Function.HasTemperateGrowth.const
    (((Complex.I * m) • (1 : SpinMatrix)) i j))

theorem dirac_growth (m : ℝ) (k : Space) (i j : Fin 4) :
    Function.HasTemperateGrowth (fun E => dirac m (momentum k E) i j) :=
  (slash_growth k i j).sub (Function.HasTemperateGrowth.const
    (((Complex.I * m) • (1 : SpinMatrix)) i j))

def applySymbol (f : ℝ → ℂ) := SchwartzMap.smulLeftCLM ℂ f

theorem apply_eq {f : ℝ → ℂ} (hf : f.HasTemperateGrowth) (φ : Test) (E : ℝ) :
    applySymbol f φ E = f E * φ E := by
  rw [applySymbol, SchwartzMap.smulLeftCLM_apply_apply hf, smul_eq_mul]

def spinor (ω m : ℝ) (k : Space) (i j : Fin 4) : Test →L[ℂ] ℂ :=
  (TimeOrdered.boundary ω).comp (applySymbol fun E => numerator m k E i j)

theorem spinor_limit (hw : 0 < ω) (m : ℝ) (k : Space) (i j : Fin 4) (φ : Test) :
    Tendsto (fun ε => ∫ E, (TimeOrdered.scalar ω ε E * numerator m k E i j) * φ E)
      (𝓝[>] 0) (𝓝 (spinor ω m k i j φ)) := by
  have h := TimeOrdered.limit hw (applySymbol (fun E => numerator m k E i j) φ)
  simp_rw [apply_eq (numerator_growth m k i j), ← mul_assoc] at h
  exact h

theorem factor (h : Dispersion ω m k) (E : ℝ) :
    dirac m (momentum k E) * numerator m k E = TimeOrdered.symbol ω E • (1 : SpinMatrix) := by
  rw [numerator, dirac_factor, denominator h, QED.real_smul_matrix, TimeOrdered.symbol]
  push_cast
  rfl

theorem spinor_contact (hw : 0 < ω) (h : Dispersion ω m k) (i j : Fin 4) (φ : Test) :
    (∑ a, spinor ω m k a j (applySymbol (fun E => dirac m (momentum k E) i a) φ)) =
      (1 : SpinMatrix) i j * ∫ E, φ E := by
  have htest :
      (∑ a, applySymbol (fun E => numerator m k E a j)
        (applySymbol (fun E => dirac m (momentum k E) i a) φ)) =
      (1 : SpinMatrix) i j • applySymbol (TimeOrdered.symbol ω) φ := by
    ext E
    simp only [_root_.sum_apply, apply_eq (numerator_growth m k _ _),
      apply_eq (dirac_growth m k _ _), _root_.smul_apply,
      apply_eq (TimeOrdered.symbol_growth ω), smul_eq_mul]
    have he := congrArg (fun M : SpinMatrix => M i j) (factor h E)
    change (∑ a, dirac m (momentum k E) i a * numerator m k E a j) =
      TimeOrdered.symbol ω E * (1 : SpinMatrix) i j at he
    rw [← mul_assoc, mul_comm ((1 : SpinMatrix) i j), ← he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [spinor, ContinuousLinearMap.comp_apply]
  rw [← map_sum, htest, map_smul, applySymbol, TimeOrdered.contact hw, smul_eq_mul]


theorem spinor_away (h : Dispersion ω m k) {E : ℝ} (he : ω^2 - E^2 ≠ 0)
    (i j : Fin 4) :
    Tendsto (fun ε => TimeOrdered.scalar ω ε E * numerator m k E i j)
      (𝓝[>] 0) (𝓝 (electron m (momentum k E) i j)) := by
  have ht := (TimeOrdered.away he).mul_const (numerator m k E i j)
  rw [electron, denominator h, QED.real_smul_matrix, Matrix.smul_apply, smul_eq_mul]
  rw [one_div] at ht
  exact ht

theorem photon_denominator (h : Dispersion ω 0 k) (E : ℝ) :
    Forces.ksq (momentum k E) = ω ^ 2 - E^2 := by
  have he := denominator h E
  simpa [QED.dot_expand, Forces.ksq_eq] using he

def vector (ω : ℝ) (J : Four) (i : Fin 4) : Test →L[ℂ] ℂ :=
  (J i : ℂ) • TimeOrdered.boundary ω

theorem photon_limit (hw : 0 < ω) (J : Four) (i : Fin 4) (φ : Test) :
    Tendsto (fun ε => ∫ E, ((J i : ℂ) * TimeOrdered.scalar ω ε E) * φ E)
      (𝓝[>] 0) (𝓝 (vector ω J i φ)) := by
  simp_rw [mul_assoc, integral_const_mul]
  exact (TimeOrdered.limit hw φ).const_mul (J i : ℂ)

theorem photon_contact (hw : 0 < ω) (h : Dispersion ω 0 k) (J : Four) (i : Fin 4)
    (φ : Test) :
    vector ω J i (applySymbol (fun E => (Forces.ksq (momentum k E) : ℂ)) φ) =
      (J i : ℂ) * ∫ E, φ E := by
  have hs : (fun E => (Forces.ksq (momentum k E) : ℂ)) = TimeOrdered.symbol ω := by
    funext E
    rw [photon_denominator h, TimeOrdered.symbol]
    push_cast
    rfl
  rw [hs, vector, _root_.smul_apply, applySymbol, TimeOrdered.contact hw, smul_eq_mul]

theorem photon_away (h : Dispersion ω 0 k) {E : ℝ} (he : ω^2 - E^2 ≠ 0)
    (J : Four) (i : Fin 4) :
    Tendsto (fun ε => (J i : ℂ) * TimeOrdered.scalar ω ε E)
      (𝓝[>] 0) (𝓝 ((photon 1 (momentum k E) J i : ℝ) : ℂ)) := by
  simpa [photon, photon_denominator h, div_eq_mul_inv] using
    (TimeOrdered.away he).const_mul (J i : ℂ)

end
end FromAxioms.FreePropagators
