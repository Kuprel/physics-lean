import FromAxioms.ResetFlux
import FromAxioms.NullSlab

/-!
# Solving the linearized optical equations for the reset

Start with unit area and zero expansion. In affine coordinates
T(x(v)) = ℏ flux(v) / J(v)². Integrate the two equations with the
actual source. The area estimate uses its first moment about the
final cut, not its unweighted integral.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open NullSlab

def integrated (R : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ v in (0:ℝ)..chart R s, f v
def source (R ℏ v : ℝ) := ℏ * flux R v / J R v
def solution (G ℏ R : ℝ) : Pencil where
  A s := 1 - 8*π*G*(s*integrated R (source R ℏ) s -
    integrated R (fun v => x R v*source R ℏ v) s)
  θ s := -(8*π*G) * integrated R (source R ℏ) s
  T s := source R ℏ (chart R s) / J R (chart R s)

variable {G ℏ R s : ℝ}

theorem x_cont (R : ℝ) : Continuous (x R) :=
  continuous_iff_continuousAt.mpr fun v => (x_rate R v).continuousAt

theorem J_cont (R : ℝ) : Continuous (J R) := by unfold J; fun_prop

theorem source_cont (hr : 0 < R) (ℏ : ℝ) : Continuous (source R ℏ) :=
  (continuous_const.mul (flux_cont R)).div (J_cont R) (fun v => (positive hr v).ne')

theorem integrated_rate (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (h : Continuous f) :
    HasDerivAt (integrated R f) (f (chart R s) * (J R (chart R s))⁻¹) s :=
  (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).comp s (chart_rate hr hs)

theorem T_cont (G ℏ : ℝ) (hr : 0 < R) :
    ContinuousOn (solution G ℏ R).T (Icc (0:ℝ) 1) := by
  have hc : ContinuousOn (chart R) (Icc (0:ℝ) 1) := fun s hs =>
    (chart_rate hr hs).continuousAt.continuousWithinAt
  exact ((source_cont hr ℏ).comp_continuousOn hc).div
    ((J_cont R).comp_continuousOn hc) (fun s _ => (positive hr _).ne')

theorem focus (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) :
    Focusing G (solution G ℏ R) where
  area s hs := by
    have h₀ := integrated_rate hr hs (source_cont hr ℏ)
    have h₁ := integrated_rate hr hs ((x_cont R).mul (source_cont hr ℏ))
    apply (((((hasDerivAt_id' s).fun_mul h₀).fun_sub h₁).const_mul (8*π*G)).const_sub 1).congr_deriv
    simp only [solution,Pi.mul_apply,x_chart hr hs]
    ring
  ray s hs := by
    simpa only [solution,div_eq_mul_inv] using!
      (integrated_rate hr hs (source_cont hr ℏ)).const_mul (-(8*π*G))
  stress := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le zero_le_one]
    exact T_cont G ℏ hr)
  contracting s hs := by
    have hc := chart_maps hr hs
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    refine intervalIntegral.integral_nonneg hc.1 (fun v hv => ?_)
    exact div_nonneg (mul_nonneg hh.le (flux_bounds R ⟨hv.1,hv.2.trans hc.2⟩).1)
      (positive hr v).le

theorem initial (G ℏ : ℝ) (hr : 0 < R) :
    (solution G ℏ R).A 0 = 1 ∧ (solution G ℏ R).θ 0 = 0 := by
  have he := chart_x hr 0
  rw [(ends hr).1] at he
  simp [solution,integrated,he]

def bill (G ℏ R : ℝ) :=
  ((solution G ℏ R).A 0 - (solution G ℏ R).A 1) / (4*G*ℏ)

theorem cost (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) :
    bill G ℏ R ≤ 2 / (R*mass) := by
  let f := source R ℏ
  have hc : Continuous f := source_cont hr ℏ
  have hc' : Continuous (fun v => x R v * f v) := (x_cont R).mul hc
  have hi : (∫ v in (0:ℝ)..1, f v - x R v*f v) ≤ ℏ*(1/R)*(1/π/mass) := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hc.sub hc').intervalIntegrable 0 1)
      (intervalIntegrable_const (c := ℏ*(1/R)*(1/π/mass))) (fun v hv => by
        change f v - x R v*f v ≤ _
        calc
          _ = ℏ*((1-x R v)/J R v)*flux R v := by unfold f source; ring
          _ ≤ ℏ*(1/R)*flux R v := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (weight hr v) hh.le) (flux_bounds R hv).1
          _ ≤ _ := mul_le_mul_of_nonneg_left (flux_bounds R hv).2 (by positivity))
    simpa using hb
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)] at hi
  have he := chart_x hr 1
  rw [(ends hr).2] at he
  rw [bill,(initial G ℏ hr).1]
  simp only [solution,integrated,he,one_mul,sub_sub_cancel]
  refine (div_le_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 8*π*G)).trans ?_)
  have hp := mass_pos
  apply le_of_eq
  field_simp
  ring


end
end FromAxioms.LocalReset
