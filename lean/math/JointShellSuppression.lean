import math.JointShellCut
import math.JointShellDyadic

/-!
# A fourth-power bound from a conserved tensor identity

Choosing the stress coefficient L² leaves an upper bound by one fixed
finite stress distribution on the same set of invariant masses.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {t L : ℝ} {V : Set (ℝ × ℝ)}

variable {A B D : Data X} {S : Set ℝ} {μ : Measure ℝ} {F : ℝ → ℝ}

def WardBalance (D B A : Data X) (L : ℝ) :=
  Balance (massTerm A 3 (by norm_num)) (timeTerm D (2*L^2) (by positivity))
    (massTerm D (3+2*L^2) (by positivity)) (massTerm B (3*L^4) (by positivity))

theorem WardBalance.upper (h : WardBalance D B A L) (p : 0 < L) (a : L ≤ 1)
    (b : MeasurableSet S) (u : S ⊆ Iic L) :
    exp (-3) * D.atGate.real S ≤ L^4 * B.atGate.real S := by
  have f := (trace_side D b u a).trans (Balance.bound h (gate S))
  have r := (le_of_add_le_add_left f).trans (stress_side B b u)
  apply le_of_mul_le_mul_left _ (show 0 < 3*L^2 by positivity)
  linarith only [r]

theorem density_low {y : ℝ × ℝ} (b : y.1 ∈ Icc (0:ℝ) 1) (c : y.2 ∈ Ioc (2:ℝ) 3) :
    exp (-3) ≤ density 0 1 y := by
  have e := b.2.trans_lt ((show (1:ℝ) < 2 from by norm_num).trans c.1)
  have j : 1 ≤ √(y.2^2-y.1^2) := by
    rw [le_sqrt (by norm_num) (by nlinarith [b.1,b.2,c.1])]
    nlinarith [b.1,b.2,c.1]
  rw [density,ite_eq_left e,coefficient,Nat.mul_zero,pow_zero,one_mul,MassProfile.shell,neg_one_mul]
  exact (exp_le_exp.mpr (neg_le_neg c.2)).trans
    (le_mul_of_one_le_left (exp_pos _).le j)

theorem density_floor (d : MassUV.Law F μ) (v : μ S ≠ ⊤) (b : MeasurableSet S)
    (u : S ⊆ Icc 0 1) :
    exp (-3)*μ.real S ≤ (shells μ).real (gate S) := by
  have f : μ.prod (volume : Measure ℝ) (gate S) ≠ ⊤ := by
    rw [gate,Measure.prod_prod]
    exact ENNReal.mul_ne_top v (measure_Ioc_lt_top.ne)
  have i := density_finite d 0 zero_lt_one
  have r : (∫ _y in gate S, exp (-3) ∂μ.prod (volume : Measure ℝ)) = exp (-3)*μ.real S := by
    rw [setIntegral_const,smul_eq_mul,gate,measureReal_prod_prod,Real.volume_real_Ioc]
    norm_num [mul_comm]
  rw [← r,Measure.real,shells,withDensity_apply _ (measurable_gate b),
    ← ofReal_integral_eq_lintegral_ofReal i.integrableOn (ae_of_all _ (density_nonneg _ _)),
    ENNReal.toReal_ofReal (integral_nonneg (density_nonneg _ _))]
  refine integral_mono_ae (integrableOn_const f) i.integrableOn ?_
  filter_upwards [ae_restrict_mem (measurable_gate b)] with y a using density_low (u a.1) a.2

theorem suppression (d : MassUV.Law F μ) (v : μ (Icc 0 1) ≠ ⊤)
    (e : D.pairs = shells μ) (h : ∀ L > 0, L ≤ 1 → ∃ A, WardBalance D B A L) :
    Control μ B.atGate (exp 6) := by
  refine ⟨B.gate_finite,v,(exp_pos _).le,?_⟩
  intro L p a S b u
  obtain ⟨A,z⟩ := h L p a
  have w := u.trans (Icc_subset_Icc_right a)
  have f := density_floor d (ne_top_of_le_ne_top v (measure_mono w)) b w
  have j := z.upper p a b (u.trans Icc_subset_Iic_self)
  have r : D.atGate.real S = (shells μ).real (gate S) := by
    rw [Data.atGate,Measure.real,window_apply _ _ b,e]
    rfl
  rw [← r] at f
  have q := (mul_le_mul_of_nonneg_left f (exp_pos (-3)).le).trans j
  have k := mul_le_mul_of_nonneg_left q (exp_pos 6).le
  rw [← mul_assoc,← exp_add,← mul_assoc,← exp_add] at k
  norm_num at k
  rwa [mul_assoc]

end
end Theory.JointShell
