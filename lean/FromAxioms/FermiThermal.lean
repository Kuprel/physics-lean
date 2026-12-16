import FromAxioms.FermiAverage

/-!
# The chemical potential at fixed density

Thermal occupation is a probability mixture of the filled spheres of
`FermiDOS`. Integrating their counts and energies against K gives N/N₀
and U/(N₀ E_F), respectively, with N₀ the reference particle number.
-/
namespace FromAxioms.FermiGas
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ContDiff

theorem occupation_level {t : ℝ} (ht : 0 < t) (e m : ℝ) :
    (∫ x in {x | e < L x (t,m)}, K x) = occupation ((e-m)/t) := by
  rw [← tail]
  have he : {x | e < L x (t,m)} = Ioi ((e-m)/t) := by
    ext x
    simp only [mem_ofPred_eq,L_apply,mem_Ioi,div_lt_iff₀ ht]
    constructor <;> intro <;> linarith
  rw [he]

def number := average (fun _ => 1) filled
def energyMean := average (fun _ => 1) stored
def first := average id filled

theorem filled_bound (z : ℝ) : |filled z| ≤ (1+|z|)^2 := by
  rw [filled,abs_mul,abs_of_nonneg (sqrt_nonneg z),sq]
  have he : √z ≤ 1 + |z| := Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [le_abs_self z,abs_nonneg z,sq_nonneg |z|]⟩
  gcongr
  linarith

theorem fill_data {w : ℝ → ℝ} (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1+|x|) :
    Data w filled density := by
  refine ⟨hw,hb,filled_deriv,density_cont,fun z => ?_,fun z => ?_⟩
  · refine (filled_bound z).trans ?_
    nlinarith [mul_nonneg (sq_nonneg (1+|z|)) (abs_nonneg z),sq_nonneg (1+|z|)]
  · refine (density_bound z).trans ?_
    nlinarith [abs_nonneg z,sq_nonneg |z|]

theorem count_data : Data (fun _ => 1) filled density :=
  fill_data continuous_const (fun x => by simp [abs_nonneg x])

theorem first_data : Data id filled density :=
  fill_data continuous_id (fun x => by simp)

theorem energy_data : Data (fun _ => 1) stored (fun z => z*density z) := by
  refine ⟨continuous_const,count_data.limit,stored_deriv,continuous_id.mul density_cont,
    fun z => ?_,fun z => ?_⟩
  · rw [stored,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/5)]
    calc
      _ ≤ 2 * (1+|z|) * (1+|z|)^2 := by
        gcongr
        · norm_num
        · linarith
        · exact filled_bound z
      _ = _ := by ring
  · rw [abs_mul]
    calc
      _ ≤ (1+|z|)*(2*(1+|z|)) := by
        gcongr
        · linarith
        · exact density_bound z
      _ = _ := by ring


/-- Separate the derivative into the change of particle number and
a term that carries an explicit factor of temperature. -/
theorem split_energy (p : Params) :
    fderiv ℝ energyMean p =
      p.2 • fderiv ℝ number p + p.1 • fderiv ℝ first p := by
  rw [energyMean,number,first,(energy_data.diff_average p).fderiv,
    (count_data.diff_average p).fderiv,(first_data.diff_average p).fderiv,
    ← integral_smul,← integral_smul]
  erw [← integral_add ((count_data.lin_int p).smul p.2) ((first_data.lin_int p).smul p.1)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.smul_apply,lin,L_apply,id_eq,smul_smul,← add_smul]
  congr 1
  ring

theorem base_count : number (0,1) = 1 := by
  simp [number,average,term,L_apply,filled,norm_K]

theorem count_partial (r : ℝ) : fderiv ℝ number (0,1) (0,r) = 3/2 * r := by
  rw [number,count_data.applied]
  simp [L_apply,density,integral_mul_const,integral_const_mul,norm_K]

theorem regular :
    ((fderiv ℝ number (0,1)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => 3/2*x
      invFun := fun y => 2/3*y
      left_inv := fun x => by dsimp; ring
      right_inv := fun y => by dsimp; ring
      map_add' := fun x y => by ring
      map_smul' := fun x y => by simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e,ContinuousLinearMap.ext fun x => (count_partial x).symm⟩

def Fixed (μ : ℝ → ℝ) : Prop :=
  μ 0 = 1 ∧ ContDiffAt ℝ 1 μ 0 ∧ ∀ᶠ t in 𝓝 0, number (t,μ t) = 1

theorem solve_density :
    ∃ μ, Fixed μ ∧ ∀ᶠ p in 𝓝 ((0,1) : Params), number p = 1 ↔ μ p.1 = p.2 := by
  have h : ContDiffAt ℝ 1 number (0,1) := count_data.smooth_average.contDiffAt
  refine ⟨h.implicitFunction one_ne_zero regular,
    ⟨h.implicitFunction_apply_self one_ne_zero regular,
    h.contDiffAt_implicitFunction one_ne_zero regular,?_⟩,?_⟩
  · simpa only [base_count] using h.eventually_apply_implicitFunction one_ne_zero regular
  · simpa only [base_count] using h.eventually_apply_eq_iff_implicitFunction one_ne_zero regular


end
end FromAxioms.FermiGas
