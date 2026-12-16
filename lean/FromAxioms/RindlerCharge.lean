import FromAxioms.PalatiniDensity

/-!
# A nonzero charge on a flat bifurcation surface

In polynomial coordinates centered at each point of a Rindler cut,
check the field equations, infinitesimal covariance for every generator,
and the stationary data of the boost. The curvature is zero, so the R²
correction leaves the quarter-area law unchanged.
-/

namespace FromAxioms.RindlerCharge
noncomputable section
open BifurcationCharge CovariantDensity PalatiniDensity NoetherPotential GravityCharge
open MvPolynomial

abbrev Poly := MvPolynomial Index ℝ

def chart : Chart 4 Poly where
  d := fun i => pderiv i
  x := X
  coord i j := by simp [pderiv_X,Pi.single_apply,eq_comm]
  commute := Curvature.polynomial_derivatives_commute 4

def model (κ : ℝ) : Patch Poly where
  D := chart
  g := Horizon.eta.map C
  gi := Horizon.eta.map C
  v := 1
  Γ := 0
  ξ := fun i => ∑ j, C (κ * boost i j) * X j
  ev := aeval 0

variable (G c α κ : ℝ)

theorem adapted : Adapted (model κ) := by
  have h : Horizon.eta * Horizon.eta = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Horizon.eta,Matrix.mul_apply,Fin.sum_univ_four]
  constructor
  · change Horizon.eta.map C * Horizon.eta.map C = (1 : Form Poly)
    rw [← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [model,Horizon.eta]
  · exact map_one _
  · ext i j
    simp [model]

theorem origin : ∀ i, (model κ).ev ((model κ).ξ i) = 0 := by
  intro i
  simp [model]

theorem rate (i j : Index) :
    (event (model κ) G c 0 α).velocity i j = κ * boost i j := by
  simp [Event.velocity,event,model,chart,map_sum,pderiv_X,Pi.single_apply,mul_ite]

theorem fixed : (event (model κ) G c 0 α).Fixed κ := by
  refine ⟨origin κ,?_,?_,?_⟩
  · intro i j
    rw [rate,rate]
    fin_cases i <;> fin_cases j <;> norm_num [boost,sign]
  · intro i j hj
    rw [rate]
    have a : j ≠ 0 := by intro h; rw [h] at hj; norm_num at hj
    have b : j ≠ 1 := by intro h; rw [h] at hj; norm_num at hj
    simp [boost,a,b]
  · rw [rate]
    simp [boost]

theorem flat (a b : Index) : Curvature.curvature chart.d (model κ).Γ a b = 0 := by
  simp only [Curvature.curvature,model,Pi.zero_apply,Curvature.dMat_zero,zero_mul,sub_zero,add_zero]

theorem ricci : Curvature.ricci chart.d (model κ).Γ = 0 := by
  ext i j
  simp [Curvature.ricci,flat]

theorem scalar_zero : r (model κ) = 0 := by
  change Curvature.scalar chart.d (model κ).Γ _ = 0
  simp [Curvature.scalar,ricci]

theorem lagrangian_zero : lagrangian (model κ) G c 0 α = 0 := by
  simp [lagrangian,scalar_zero]

theorem parallel (a b : Index) (s : Slot 4) :
    chart.d a ((theory (model κ) G c 0 α).conn.grad b s) = 0 := by
  simp only [Theory.conn,connection,theory,K,prefactor,scalar_zero,mul_zero,add_zero,mul_one]
  simp [model,chart,apply_ite (pderiv a : Derivation ℝ Poly Poly),
    Derivation.leibniz]

theorem field : (theory (model κ) G c 0 α).OnShell chart := by
  constructor
  · intro s
    change prefactor (model κ) G c α * Curvature.ricci chart.d (model κ).Γ s.1 s.2 -
      _ * lagrangian (model κ) G c 0 α * _ - ∑ a, chart.d a 0 = 0
    simp [ricci,lagrangian_zero]
  · intro s
    unfold Partials.euler
    simp only [parallel,Finset.sum_const_zero,sub_zero]
    rcases s with ⟨b,i,j⟩
    simp [Theory.conn,theory,connection,N,model]

theorem flux (ξ : Vec 4 Poly) :
    (theory (model κ) G c 0 α).conn.potential (lie chart (theory (model κ) G c 0 α).Γ ξ) =
    boundary chart (principal chart (theory (model κ) G c 0 α) ξ) := by
  have h (s : Slot 4) : transport chart (theory (model κ) G c 0 α).Γ ξ s = 0 := by
    rcases s with ⟨b,i,j⟩
    simp [theory,model,transport]
  funext a
  simp only [Partials.potential,Fintype.sum_prod_type,lie,h,boundary,div,principal,
    map_sum,Derivation.leibniz,parallel,mul_zero,add_zero,smul_eq_mul]

theorem covariance : (theory (model κ) G c 0 α).Covariant chart := by
  intro ξ
  have he := field G c α κ
  rw [Theory.variation,Partials.on_shell _ _ _ he.1,Partials.on_shell _ _ _ he.2,
    flux,div_boundary chart (skew_principal _ _ ξ)]
  simp [div,Partials.potential,theory,lagrangian_zero]

theorem solution : Solution (model κ) G c 0 α κ :=
  ⟨adapted κ,fixed G c α κ,field G c α κ,covariance G c α κ⟩

open MeasureTheory

/-- Each point of a finite Rindler cut can use the same translated chart. -/
theorem entropy {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {G c κ ℏ kB : ℝ} (hk : κ ≠ 0) (hg : 0 < G) (hc : 0 < c) (hh : 0 < ℏ) :
    WaldEntropy.entropy μ (fun _ => event (model κ) G c 0 α) ℏ kB κ =
      kB * WaldEntropy.area μ / (4 * (G * ℏ / c^3)) := by
  have hs : ∀ᵐ _y ∂μ, Solution (model κ) G c 0 α κ :=
    Filter.Eventually.of_forall fun _ => solution _ _ _ _
  have hi : Integrable (fun _ : Y => (model κ).ev (r (model κ))) μ := integrable_const _
  simpa [scalar_zero] using quadratic (F := fun _ => model κ) (kB := kB) hk hg hc hh hs hi

end
end FromAxioms.RindlerCharge
