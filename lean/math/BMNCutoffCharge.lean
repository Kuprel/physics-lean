import math.BMNCutoffThreshold

/-!
# The cutoff condition in integer charge units
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Filter Topology Modes Real
variable {ι : Type*} {F : Filter ι} {M J : ι → ℕ} {g : ℝ}

def inverseCharge (J : ι → ℕ) (i : ι) := (J i:ℝ)⁻¹

theorem charge_regime (hM : Tendsto M F atTop) (hJ : Tendsto J F atTop) :
    Regime F M (inverseCharge J) where
  grows := hM
  small := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hJ)
  positive := by
    filter_upwards [hJ.eventually (eventually_gt_atTop 0)] with i hi
    unfold inverseCharge
    positivity

def Achieved (F : Filter ι) (M J : ι → ℕ) (g : ℝ) (n : ℕ) (b : ℝ) :=
  ∃ e : ι → ℝ, (∀ᶠ i in F, Level (M i) g (1/(J i:ℝ)) (e i)) ∧
    Tendsto (fun i => J i * (e i - bulkEnergy g n)) F (𝓝 b)

theorem achieved_iff (hJ : Tendsto J F atTop) (M : ι → ℕ) (g : ℝ) (n : ℕ) (b : ℝ) :
    Achieved F M J g n b ↔ Realized F M (inverseCharge J) g n b := by
  simp only [Achieved,Realized,LevelAt,response,inverseCharge,one_div,div_inv_eq_mul,
    mul_comm (_ - bulkEnergy g n)]
  constructor
  · rintro ⟨e,h,he⟩
    refine ⟨e,h,?_,he⟩
    have d := (he.div_atTop (tendsto_natCast_atTop_atTop.comp hJ)).add_const (bulkEnergy g n)
    rw [zero_add] at d
    apply d.congr'
    filter_upwards [hJ.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Function.comp_def,mul_div_cancel_left₀ _ (by positivity : (J i:ℝ) ≠ 0),
      sub_add_cancel]
  rintro ⟨e,h,_,he⟩
  exact ⟨e,h,he⟩

theorem load_eq (M J : ι → ℕ) (i : ι) :
    load (M i) (inverseCharge J i) = ((M i:ℝ)+1)^2/(J i:ℝ) := by
  rw [load,inverseCharge,count,div_eq_inv_mul]

/-- No level selection, preliminary convergence or scaling law is assumed. -/
theorem charge_threshold (hg : 0 < g) (hM : Tendsto M F atTop)
    (hJ : Tendsto J F atTop) (n : ℕ) :
    Achieved F M J g n (-2*(g*(n:ℝ)^2)) ↔
      Tendsto (fun i => ((M i:ℝ)+1)^2/(J i:ℝ)) F (𝓝 0) := by
  rw [achieved_iff hJ]
  simpa only [load_eq,Modes.shift] using realizes_iff hg (charge_regime hM hJ) n

end
end Theory.PlaneWave.Cutoff
