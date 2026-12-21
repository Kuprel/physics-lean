import math.EnergyPower

/-!
# Integrating a radial profile down by two dimensions

Bound the primitive P by explicitly integrating the power that
controls the tail. This argument also applies at zero mass.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {F G : ℝ → ℝ} {n k : ℕ} {t s : ℝ}

structure Decay (n : ℕ) (F : ℝ → ℝ) : Prop where
  cont : ∀ t, 0 < t → ContinuousAt F t
  nonneg : ∀ t, 0 < t → 0 ≤ F t
  bound : ∀ t, 0 < t → ∃ C, ∀ r, t ≤ r → r^n * F r ≤ C

theorem Sixth.decay {A : Data} (d : Sixth A) : Decay 6 A.Y := by
  refine ⟨fun t p => (A.dy t p).continuousAt,fun t p => (A.pos t p).le,?_⟩
  intro t p
  refine ⟨t^6*A.Y t,fun r b => ?_⟩
  have q := p.trans_le b
  have j := d _ _ p b
  rwa [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (A.Y r)] at j

def primitive (F : ℝ → ℝ) (t : ℝ) := ∫ r in Ioi t, r*F r

theorem power_finite (p : 0 < t) (u : 0 < n) (C : ℝ) :
    IntegrableOn (fun r : ℝ => C/r^(n+1)) (Ioi t) ∧
    (∫ r in Ioi t, C/r^(n+1)) = C/n/t^n := by
  let a := -((n+1:ℕ):ℝ)
  have b : 0 < (n:ℝ) := by positivity
  have s : a < -1 := by unfold a; push_cast; linarith
  have e (r : ℝ) (h : r ∈ Ioi t) : C * r^a = C/r^(n+1) := by
    unfold a
    rw [Real.rpow_neg (p.trans h).le,Real.rpow_natCast,div_eq_mul_inv]
  constructor
  · apply ((integrableOn_Ioi_rpow_of_lt s p).const_mul C).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r h using e r h
  rw [← setIntegral_congr_fun measurableSet_Ioi e,integral_const_mul,
    integral_Ioi_rpow_of_lt s p,show a+1 = -(n:ℝ) by unfold a; push_cast; ring,
    Real.rpow_neg p.le,Real.rpow_natCast]
  ring

theorem Decay.majorant (d : Decay (n+2) F) (p : 0 < t) :
    ∃ C, ∀ r, t ≤ r → |r*F r| ≤ C/r^(n+1) := by
  obtain ⟨C,a⟩ := d.bound t p
  refine ⟨C,fun r b => ?_⟩
  have q := p.trans_le b
  rw [abs_of_nonneg (mul_nonneg q.le (d.nonneg _ q)),le_div_iff₀ (by positivity),
    mul_right_comm,← pow_succ',show n+1+1=n+2 by omega]
  exact a r b

theorem Decay.integrable (d : Decay (n+2) F) (u : 0 < n) (p : 0 < t) :
    IntegrableOn (fun r => r*F r) (Ioi t) := by
  obtain ⟨C,b⟩ := d.majorant p
  have c : ContinuousOn (fun r => r*F r) (Ioi t) :=
    fun _ y => (continuousAt_id.mul (d.cont _ (p.trans y))).continuousWithinAt
  refine (power_finite p u C).1.mono' (c.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r h
  rw [Real.norm_eq_abs]
  exact b r (mem_Ioi.mp h).le

end
end Theory.RadialEnergy
