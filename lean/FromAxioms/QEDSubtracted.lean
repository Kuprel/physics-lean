import FromAxioms.PVRemoval

/-!
# Finite one-loop two-point functions

The results are Euclidean momentum-subtraction form factors for a
massive electron. The limits are taken after the regulated radial
integrals and the parameter integration. No analytic continuation
across a production threshold is used.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology

def renormalizedA (e m s : ℝ) :=
  loopFactor e * ∫ x in (0:ℝ)..1, 2*(1-x)*(log (m^2) - log (fermionD (m^2) s x))

def renormalizedB (e m s : ℝ) :=
  loopFactor e * ∫ x in (0:ℝ)..1, 4*m*(log (m^2) - log (fermionD (m^2) s x))

def renormalizedPi (e m s : ℝ) :=
  loopFactor e * ∫ x in (0:ℝ)..1, 8*u x*(log (m^2) - log (photonD (m^2) s x))

theorem finite {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (e : ℝ) :
    Tendsto (fun R => kineticPart e m R s + (counterterms e m R).z₂)
      atTop (𝓝 (renormalizedA e m s)) ∧
    Tendsto (fun R => scalarPart e m R s + m*(counterterms e m R).z₂ +
      (counterterms e m R).mass) atTop (𝓝 (renormalizedB e m s)) ∧
    Tendsto (fun R => photon e (m^2) R s + (counterterms e m R).z₃)
      atTop (𝓝 (renormalizedPi e m s)) := by
  have hp := sq_pos_of_pos hm
  have hc : Continuous (fermionD (m^2) s) := by unfold fermionD; fun_prop
  have hD : ∀ x ∈ Icc (0:ℝ) 1, m^2 ≤ fermionD (m^2) s x :=
    fun x hx => le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2) hs)
  have hP : ∀ x ∈ Icc (0:ℝ) 1, m^2 ≤ photonD (m^2) s x :=
    fun x hx => le_add_of_nonneg_right (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hs)
  have hc' : Continuous (photonD (m^2) s) := by unfold photonD u; fun_prop
  have hz (R : ℝ) := (unique e m R (counterterms e m R)).mpr rfl
  have hsA := subtract_zero false e hp hc (w := fun x => 2*(1-x)) (by fun_prop) hD
  have hsB := subtract_zero false e hp hc (w := fun _ => 4*m) (by fun_prop) hD
  have hsP := subtract_zero true e hp hc' (w := fun x => 8*u x) (by unfold u; fun_prop) hP
  refine ⟨hsA.congr (fun R => ?_),hsB.congr (fun R => ?_),hsP.congr (fun R => ?_)⟩
  · have h := (hz R).1
    simp only [kineticPart,fermionD,mul_zero,add_zero] at h
    simp only [kineticPart,regulator,Bool.false_eq_true,if_false]
    rw [add_comm] at h
    rw [eq_neg_of_add_eq_zero_left h,sub_eq_add_neg]
  · have h := (hz R).2.1
    simp only [scalarPart,fermionD,mul_zero,add_zero] at h
    simp only [scalarPart,regulator,Bool.false_eq_true,if_false]
    linear_combination -h
  · have h := (hz R).2.2.1
    simp only [photon,photonD,mul_zero,add_zero] at h
    simp only [photon,regulator,if_true]
    linear_combination -h


end
end FromAxioms.QEDLoop
