import FromAxioms.UehlingSpectrum

/-!
# Integrability of the spectral superposition and its large-r bound
-/
namespace FromAxioms.Uehling
noncomputable section
open Real Set Filter MeasureTheory Topology

def tail (m r t : ℝ) := weight t * exp (-(mass m t * r))
def shape (m r : ℝ) := ∫ t in Ioi (1:ℝ), tail m r t
def transform (m Q : ℝ) := ∫ t in Ioi (1:ℝ), pole m Q t

variable {m Q r : ℝ}

theorem pole_bound (hm : 0 < m) (hq : 0 ≤ Q) :
    IntegrableOn (pole m Q) (Ioi 1) ∧ 0 ≤ transform m Q ∧
      transform m Q ≤ (3/2)/(2*m)^2 := by
  let C := (3/2)/(2*m)^2
  have hi : IntegrableOn (fun t : ℝ => C * t ^ (-2:ℝ)) (Ioi 1) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) C
  have hb (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : 0 ≤ pole m Q t ∧ pole m Q t ≤ C * t ^ (-2:ℝ) := by
    have ht' : 0 < t := zero_lt_one.trans ht
    obtain ⟨h₁,h₂⟩ := weight_bounds ht
    unfold pole mass
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ 3/2 * ((2*m*t)^2)⁻¹ := mul_le_mul h₂ (inv_anti₀ (by positivity)
        (le_add_of_nonneg_left hq)) (by positivity) (by norm_num)
      _ = _ := by
        rw [Real.rpow_neg ht'.le,Real.rpow_two]
        unfold C
        field_simp
  have hf : IntegrableOn (pole m Q) (Ioi 1) := by
    refine Integrable.mono' hi (by unfold pole weight mass; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hb t ht).1]
    exact (hb t ht).2
  refine ⟨hf,setIntegral_nonneg measurableSet_Ioi (fun t ht => (hb t ht).1),?_⟩
  refine (setIntegral_mono_on hf hi measurableSet_Ioi fun t ht => (hb t ht).2).trans ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num [C]

theorem tail_bound (hm : 0 < m) (hr : 0 < r) :
    IntegrableOn (tail m r) (Ioi 1) ∧ 0 ≤ shape m r ∧
      shape m r ≤ 3/2 * exp (-(2*m*r)) / (2*m*r) := by
  have hn : -(2*m*r) < 0 := by exact neg_neg_of_pos (by positivity)
  have hi : IntegrableOn (fun t => 3/2 * exp (-(2*m*r)*t)) (Ioi (1:ℝ)) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi hn 1) _
  have hb (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) :
      0 ≤ tail m r t ∧ tail m r t ≤ 3/2 * exp (-(2*m*r)*t) := by
    obtain ⟨h₁,h₂⟩ := weight_bounds ht
    rw [tail,mass,show -(2*m*t*r) = -(2*m*r)*t by ring]
    exact ⟨by positivity,mul_le_mul_of_nonneg_right h₂ (exp_pos _).le⟩
  have hf : IntegrableOn (tail m r) (Ioi 1) := by
    refine Integrable.mono' hi (by unfold tail weight mass; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hb t ht).1]
    exact (hb t ht).2
  refine ⟨hf,setIntegral_nonneg measurableSet_Ioi (fun t ht => (hb t ht).1),?_⟩
  refine (setIntegral_mono_on hf hi measurableSet_Ioi fun t ht => (hb t ht).2).trans ?_
  rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_one,neg_div_neg_eq,mul_div_assoc]


end
end FromAxioms.Uehling
