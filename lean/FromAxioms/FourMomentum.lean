import FromAxioms.ScalarDistribution

/-!
# Spinor and photon propagators on joint tests

Use the sign and numerator conventions of FreePropagators. The photon
has one index raised and acts on a constant polarization or basis vector.
-/
namespace FromAxioms.FourMomentum
noncomputable section
open ScalarDistribution EnergySlice MomentumEndpoint MeasureTheory QEDScattering Filter Topology
open FreePropagators (Space momentum numerator)
open Soft (gam slash)
open scoped SchwartzMap

def coordinate (i : Fin 4) : Mom →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.snd ℝ Space ℝ)
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ Space ℝ)) i

theorem components (i : Fin 4) :
    Function.HasTemperateGrowth (fun z : Mom => (momentum z.1 z.2 i : ℂ)) := by
  have h := Function.Complex.hasTemperateGrowth_ofReal.comp (coordinate i).hasTemperateGrowth
  fin_cases i <;> exact h

def kg (m : ℝ) (z : Mom) := TimeOrdered.symbol (energy m z.1) z.2

theorem kg_growth (m : ℝ) : Function.HasTemperateGrowth (kg m) := by
  have h : kg m = fun z =>
      (momentum z.1 z.2 1 : ℂ)^2 + (momentum z.1 z.2 2 : ℂ)^2 +
      (momentum z.1 z.2 3 : ℂ)^2 + (m : ℂ)^2 - (momentum z.1 z.2 0 : ℂ)^2 := by
    funext z
    rw [kg,TimeOrdered.symbol,← Complex.ofReal_pow,show energy m z.1 ^ 2 = _ from dispersion m z.1]
    push_cast
    rfl
  rw [h]
  exact (((((components 1).pow 2).add ((components 2).pow 2)).add
    ((components 3).pow 2)).add (Function.HasTemperateGrowth.const _)).sub ((components 0).pow 2)

theorem slash_growth (i j : Fin 4) :
    Function.HasTemperateGrowth (fun z : Mom => slash gam (momentum z.1 z.2) i j) := by
  have h (z : Mom) : slash gam (momentum z.1 z.2) i j =
      ∑ a, (momentum z.1 z.2 a : ℂ) * gam a i j := by
    simp [slash,Matrix.sum_apply,Complex.real_smul]
  simp_rw [h,Fin.sum_univ_four]
  have ha (a : Fin 4) := (components a).mul (Function.HasTemperateGrowth.const (gam a i j))
  exact (((ha 0).add (ha 1)).add (ha 2)).add (ha 3)

def num (m : ℝ) (i j : Fin 4) (z : Mom) := numerator m z.1 z.2 i j
def op (m : ℝ) (i j : Fin 4) (z : Mom) := dirac m (momentum z.1 z.2) i j

theorem num_growth (m : ℝ) (i j : Fin 4) : Function.HasTemperateGrowth (num m i j) :=
  (slash_growth i j).add (Function.HasTemperateGrowth.const
    (((Complex.I * m) • (1 : SpinMatrix)) i j))

theorem op_growth (m : ℝ) (i j : Fin 4) : Function.HasTemperateGrowth (op m i j) :=
  (slash_growth i j).sub (Function.HasTemperateGrowth.const
    (((Complex.I * m) • (1 : SpinMatrix)) i j))

def times (g : Mom → ℂ) : Joint →L[ℂ] Joint := SchwartzMap.smulLeftCLM ℂ g

theorem multiply {g : Mom → ℂ} (h : g.HasTemperateGrowth) (f : Joint) (z : Mom) :
    times g f z = g z * f z := by
  rw [times,SchwartzMap.smulLeftCLM_apply_apply h,smul_eq_mul]

def spinor (m : ℝ) (i j : Fin 4) := (scalar m).comp (times (num m i j))
def photon (J : Four) (i : Fin 4) := (J i : ℂ) • scalar 0

theorem spinor_limit (m : ℝ) (i j : Fin 4) (f : Joint) :
    Tendsto (fun ε => ∫ z, kernel m ε z * num m i j z * f z)
      (𝓝[>] 0) (𝓝 (spinor m i j f)) := by
  have h := limit m (times (num m i j) f)
  simp_rw [multiply (num_growth m i j),← mul_assoc] at h
  exact h

theorem photon_limit (J : Four) (i : Fin 4) (f : Joint) :
    Tendsto (fun ε => ∫ z, (J i : ℂ) * kernel 0 ε z * f z)
      (𝓝[>] 0) (𝓝 (photon J i f)) := by
  simp_rw [mul_assoc,integral_const_mul]
  exact (limit 0 f).const_mul _

theorem scalar_contact (m : ℝ) (f : Joint) :
    scalar m (times (kg m) f) = ∫ z, f z := by
  rw [scalar_apply,Measure.volume_eq_prod Space ℝ,integral_prod f (f.integrable (μ := volume.prod volume))]
  apply integral_congr_ae
  filter_upwards [positive m] with k hk
  have he : atK k (times (kg m) f) =
      SchwartzMap.smulLeftCLM ℂ (TimeOrdered.symbol (energy m k)) (atK k f) := by
    ext1 E
    rw [atK_apply,multiply (kg_growth m),SchwartzMap.smulLeftCLM_apply_apply
      (TimeOrdered.symbol_growth _),smul_eq_mul]
    rfl
  rw [PoleMajorant.shell,he,TimeOrdered.contact hk]
  rfl

theorem photon_contact (J : Four) (i : Fin 4) (f : Joint) :
    photon J i (times (kg 0) f) = (J i : ℂ) * ∫ z, f z := by
  rw [photon,_root_.smul_apply,scalar_contact,smul_eq_mul]

theorem spinor_contact (m : ℝ) (i j : Fin 4) (f : Joint) :
    (∑ a, spinor m a j (times (op m i a) f)) = (1 : SpinMatrix) i j * ∫ z, f z := by
  have he : (∑ a, times (num m a j) (times (op m i a) f)) =
      (1 : SpinMatrix) i j • times (kg m) f := by
    ext1 z
    simp only [_root_.sum_apply,multiply (num_growth m _ _),multiply (op_growth m _ _),
      _root_.smul_apply,smul_eq_mul,multiply (kg_growth m)]
    have ht := congrArg (fun M : SpinMatrix => M i j)
      (FreePropagators.factor (dispersion m z.1) z.2)
    change (∑ a, op m i a z * num m a j z) = kg m z * (1 : SpinMatrix) i j at ht
    rw [← mul_assoc,mul_comm ((1 : SpinMatrix) i j),← ht,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [spinor,ContinuousLinearMap.comp_apply]
  rw [← map_sum,he,map_smul,scalar_contact,smul_eq_mul]

theorem spinor_slices (m : ℝ) (i j : Fin 4) (f : Joint) :
    spinor m i j f = ∫ k, FreePropagators.spinor (energy m k) m k i j (atK k f) := by
  rw [spinor,ContinuousLinearMap.comp_apply,scalar_apply]
  apply integral_congr_ae
  filter_upwards with k
  rw [PoleMajorant.shell,FreePropagators.spinor,ContinuousLinearMap.comp_apply]
  congr 1
  ext1 E
  rw [atK_apply,multiply (num_growth m i j),
    FreePropagators.apply_eq (FreePropagators.numerator_growth m k i j)]
  rfl

theorem photon_slices (J : Four) (i : Fin 4) (f : Joint) :
    photon J i f = ∫ k, FreePropagators.vector (energy 0 k) J i (atK k f) := by
  simp only [photon,FreePropagators.vector,_root_.smul_apply,scalar_apply,integral_smul]
  rfl

end
end FromAxioms.FourMomentum
