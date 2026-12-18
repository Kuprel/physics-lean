import math.FluidExpansion
import math.ParticleHorizon
import math.VacuumHorizon

/-!
# Past and future horizons on the two constant-pressure-ratio branches
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

variable {a H ρ p : ℝ → ℝ} {w t : ℝ}

theorem power_test {S : Set ℝ} (m : MeasurableSet S) (sub : S ⊆ Ioi 0)
    {A b : ℝ} (hp : 0 < A) (e : ∀ x, 0 < x → a x = A*x^b) :
    IntegrableOn (nullSpeed a) S ↔ IntegrableOn (fun x : ℝ => x ^ (-b)) S := by
  have f : EqOn (nullSpeed a) (fun x => A⁻¹ * x^(-b)) S := by
    intro x hx
    have hx' := mem_Ioi.mp (sub hx)
    dsimp only
    rw [nullSpeed,e x hx',one_div,rpow_neg hx'.le,mul_inv]
  have g : IntegrableOn (fun x => A⁻¹ * x^(-b)) S ↔
      IntegrableOn (fun x : ℝ => x ^ (-b)) S :=
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hp.ne')) _
  exact (show IntegrableOn (nullSpeed a) S ↔ IntegrableOn (fun x => A⁻¹*x^(-b)) S from
    ⟨fun hi => hi.congr_fun f m,fun hi => hi.congr_fun f.symm m⟩).trans g

theorem fluid_horizons (s : Solution (Ioi 0) 0 a H ρ p)
    (hp : ∀ t, 0 < t → p t = w*ρ t) (hw : -1 < w) (h0 : BigBang a) (ht : 0 < t) :
    a t = a 1*t^(2/(3*(1+w))) ∧
    (ParticleHorizon (Ioi 0) a t ↔ -1/3 < w) ∧ (FutureHorizon a t ↔ w < -1/3) := by
  have hn := s.scale 1 (mem_Ioi.mpr zero_lt_one)
  have e (x) (hx : 0 < x) := (power_law s hp hw h0 hx).1
  have c : ContinuousOn a (Ioi 0) := fun u hu => (s.continuity hu).continuousWithinAt
  have sub : Ici t ⊆ Ioi 0 := fun _ hu => ht.trans_le hu
  refine ⟨e t ht,?_,?_⟩
  · rw [particle_iff ht s.scale c,integrableOn_Ioc_iff_integrableOn_Ioo,
      power_test measurableSet_Ioo Ioo_subset_Ioi_self hn e,
      intervalIntegral.integrableOn_Ioo_rpow_iff ht, neg_lt_neg_iff, sublinear hw]
  · rw [future_iff (fun u hu => s.scale u (sub hu)) (c.mono sub),
      power_test measurableSet_Ioi (Ioi_subset_Ioi ht.le) hn e,
      integrableOn_Ioi_rpow_iff ht,neg_lt_neg_iff,superlinear hw]

theorem coasting (s : Solution (Ioi 0) 0 a H ρ p)
    (hp : ∀ t, 0 < t → p t = -1/3*ρ t) (h0 : BigBang a) (ht : 0 < t) :
    a t = a 1*t ∧ ¬ParticleHorizon (Ioi 0) a t ∧ ¬FutureHorizon a t := by
  have f := fluid_horizons s hp (by norm_num) h0 ht
  have e := (power_law s hp (by norm_num) h0 ht).1
  rw [critical,rpow_one] at e
  exact ⟨e,fun h => (lt_irrefl _) (f.2.1.mp h),fun h => (lt_irrefl _) (f.2.2.mp h)⟩

theorem negative_pressure_solution {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    Solution univ 0 (fun t => A * exp (t*h)) (fun _ => h)
      (fun _ => 3*h^2) (fun _ => -(3*h^2)) := by
  have e (t : ℝ) : 0 < A * exp (t*h) := mul_pos hA (exp_pos _)
  refine ⟨fun t _ => e t,fun _ _ => hh,?_,fun _ _ => differentiableAt_const _,?_⟩
  · intro t _
    simpa [mul_assoc] using (((hasDerivAt_id' t).mul_const h).exp.const_mul A)
  · intro t _
    exact (components (e t)).mpr (by simp)

theorem negative_pressure_horizons (s : Solution univ 0 a H ρ p)
    (hp : ∀ u, p u = -ρ u) (t : ℝ) :
    a t = a 0 * exp (t * H 0) ∧ ¬ParticleHorizon univ a t ∧
      FutureHorizon a t ∧ observerRadius a t = (H 0)⁻¹ := by
  obtain ⟨hh,scale⟩ := constant_pressure s hp
  have ha := s.scale 0 (mem_univ _)
  have hm : Monotone a := by
    intro u v huv
    rw [scale,scale v]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right huv hh.le)) ha.le
  refine ⟨scale t, past_unbounded (fun u => s.scale u (mem_univ _)) hm t,?_⟩
  have h := exponential_horizon ha hh t
  dsimp only at h
  rwa [← (show a = fun u => a 0 * exp (u * H 0) from funext scale)] at h

end
end Theory.FlatExpansion
