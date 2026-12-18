import math.EinsteinClassification

/-!
# Exactly when a natural smooth operator has the Einstein form

Compare two explicit Lorentzian metrics at the origin. Their values
there agree, but their 11 Einstein coefficients differ by one half.
A law that distinguishes them in that component determines a unique
pair (Λ,κ) and conversely. The constants range over all real Λ and all
nonzero real κ.
-/
namespace Theory.EinsteinGeometry.LorentzMetric
noncomputable section
open Matrix Curvature Realization FirstOrderAction Lovelock

def Sensitive (R : Operator) : Prop :=
  atZero (R (testMetric probeJet) 1 1) ≠ atZero (R (testMetric 0) 1 1)

def Graph (R : Operator) (Λ κ : ℝ) : Prop :=
  ∀ (M : LorentzMetric) (T : Mat 4 F), R M = T ↔ M.patch.Equation Λ κ T

theorem sensitive_iff (a b : ℝ) : Sensitive (combination a b) ↔ b ≠ 0 := by
  unfold Sensitive
  rw [test_value,test_value,probeJet,unit_response,einstein_zero]
  constructor
  · rintro h rfl
    simp at h
  · intro h e
    exact h (by linarith)

theorem graph_iff (a b Λ κ : ℝ) :
    Graph (combination a b) Λ κ ↔ κ * b = 1 ∧ κ * a = Λ := by
  constructor
  · intro h
    have e : combination Λ 1 = combination (κ*a) (κ*b) := by
      funext M
      have w := (h M _).mp rfl
      unfold Patch.Equation combination at w
      rw [combination,combination,one_smul,add_comm,w,smul_add,smul_smul,smul_smul]
    have q := coefficients_unique e
    exact ⟨q.2.symm,q.1.symm⟩
  · rintro ⟨h,k⟩ M T
    have hk : κ ≠ 0 := left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
    have e : M.patch.G + Λ • M.patch.g = κ • combination a b M := by
      rw [combination,smul_add,smul_smul,smul_smul,h,k,one_smul,add_comm]
    rw [Patch.Equation,e]
    exact ⟨fun w => congrArg (κ • ·) w,fun w => smul_right_injective (Mat 4 F) hk w⟩

theorem einstein_operator {R : Operator} (hr : Admissible R) :
    Sensitive R ↔ ∃! c : ℝ × ℝ, Graph R c.1 c.2 := by
  obtain ⟨⟨a,b⟩,h,_⟩ := (smooth_lovelock R).mp hr
  have e : R = combination a b := funext h
  rw [e,sensitive_iff]
  constructor
  · intro hb
    refine ⟨(a/b,b⁻¹),(graph_iff _ _ _ _).mpr
      ⟨inv_mul_cancel₀ hb,by rw [div_eq_mul_inv,mul_comm]⟩,?_⟩
    rintro ⟨Λ,κ⟩ hg
    obtain ⟨k,w⟩ := (graph_iff a b Λ κ).mp hg
    have f : κ = b⁻¹ := by rw [← one_div,eq_div_iff hb,k]
    exact Prod.ext (w.symm.trans (by rw [f,mul_comm,div_eq_mul_inv])) f
  · rintro ⟨⟨Λ,κ⟩,hg,_⟩
    have w := ((graph_iff a b Λ κ).mp hg).1
    exact right_ne_zero_of_mul (w.symm ▸ one_ne_zero)

theorem free_constants (Λ κ : ℝ) (hk : κ ≠ 0) :
    ∃! R : Operator, Admissible R ∧ Graph R Λ κ := by
  have g : Graph (combination (Λ/κ) κ⁻¹) Λ κ :=
    (graph_iff _ _ _ _).mpr ⟨mul_inv_cancel₀ hk,mul_div_cancel₀ _ hk⟩
  refine ⟨_,⟨all_combinations _ _,g⟩,?_⟩
  rintro R ⟨_,h⟩
  funext M
  exact (h M _).mpr ((g M _).mp rfl)

/-- No tensor field from outside the geometry is needed to deduce
this conservation law. -/
theorem conserved {R : Operator} (hr : Admissible R) (M : LorentzMetric) :
    (R M)ᵀ = R M ∧ M.patch.div (R M) = 0 := by
  obtain ⟨⟨a,b⟩,h,_⟩ := (smooth_lovelock R).mp hr
  have e : M.patch.Gᵀ = M.patch.G := by simpa [Patch.field] using M.patch.symmetric 0
  rw [h]
  constructor
  · rw [transpose_add,transpose_smul,transpose_smul,M.patch.symm,e]
  · funext d
    have hz : M.patch.div M.patch.G = 0 := by simpa using M.patch.conserved 0
    have hg : M.patch.div M.patch.g = 0 := by
      funext i
      have w := divergence_smul_metric _ _ _ _ M.patch.symm M.patch.right M.patch.compatible
        (1 : F) i
      simpa [Patch.div] using w
    rw [Patch.div,divergence_add,divergence_smul_real,divergence_smul_real]
    change (a : ℝ) • M.patch.div M.patch.g d + b • M.patch.div M.patch.G d = 0
    rw [hg,hz]
    simp

end
end Theory.EinsteinGeometry.LorentzMetric
