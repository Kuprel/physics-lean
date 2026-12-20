import math.BMNModesMixing

/-!
# An energy bound allowing the pair to change its mode number
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Matrix WithLp Filter Topology
variable {M : ℕ}

def ansatz (g z : ℝ) (n : Gap M) := basis n + z • column g n
def remainder (g : ℝ) (n : Gap M) :=
  scattering M g *ᵥ column g n - shift g n.val • column g n
def forecast (g z : ℝ) (n : ℕ) := bulkEnergy g n + z*shift g n

theorem exact_residual {g : ℝ} (hg : 0 < g) (z : ℝ) (n : Gap M) :
    hamiltonian M g z *ᵥ ansatz g z n - forecast g z n.val • ansatz g z n =
      z^2 • remainder g n := by
  have e := mix_equation hg n
  rw [← eq_sub_iff_add_eq] at e
  unfold hamiltonian ansatz forecast remainder
  simp only [mulVec_add,mulVec_smul,add_mulVec,smul_mulVec,free_basis,e]
  module

theorem unit_entry (g z : ℝ) (n : Gap M) : ansatz g z n n = 1 := by
  simp [ansatz,column,basis]

theorem magnitude_ge (g z : ℝ) (n : Gap M) : 1 ≤ magnitude (ansatz g z n) := by
  have a : ‖ansatz g z n n‖ ≤ magnitude (ansatz g z n) :=
    PiLp.norm_apply_le (toLp 2 (ansatz g z n)) n
  rwa [unit_entry,norm_one] at a

def Level (M : ℕ) (g z b : ℝ) :=
  ∃ v : Line M, v ≠ 0 ∧ hamiltonian M g z *ᵥ v = b • v

theorem band_bound {g : ℝ} (hg : 0 < g) (z : ℝ) (n : Gap M) :
    ∃ b, Level M g z b ∧ |b-forecast g z n.val| ≤ z^2 * magnitude (remainder g n) := by
  let u : Vectors M := toLp 2 (ansatz g z n)
  have hu : u ≠ 0 := by
    have h : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one (magnitude_ge g z n)
    exact norm_pos_iff.mp h
  obtain ⟨b,v,hv,e,q⟩ := spectral_error
    (isSymmetric_toEuclideanLin_iff.mpr (symmetric M hg.le z)) hu (forecast g z n.val)
  refine ⟨b,⟨v.ofLp,fun h => hv (congrArg (toLp 2) h),
    congrArg (fun x : Vectors M => x.ofLp) e⟩,?_⟩
  apply (le_mul_of_one_le_right (abs_nonneg _) (magnitude_ge g z n)).trans
  change _ ≤ ‖toLp 2 (hamiltonian M g z *ᵥ ansatz g z n -
      forecast g z n.val • ansatz g z n)‖ at q
  rw [exact_residual hg] at q
  change _ ≤ ‖z^2 • toLp 2 (remainder g n)‖ at q
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg z)] at q
  exact q


theorem derivative_bound {f : ℝ → ℝ} {a b C : ℝ}
    (h : ∀ z, |f z - (a+z*b)| ≤ z^2*C) : f 0 = a ∧ HasDerivAt f b 0 := by
  have e := h 0
  have r : f 0 = a := by simpa [abs_nonpos_iff,sub_eq_zero] using e
  refine ⟨r,hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have u : Tendsto (fun z : ℝ => |z| * C) (𝓝[≠] 0) (𝓝 0) := by
    have l : Tendsto (fun z : ℝ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using l.abs.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have p : z ≠ 0 := hz
  simp only [zero_add,r,smul_eq_mul,Real.norm_eq_abs]
  rw [show z⁻¹*(f z-a)-b = (f z-(a+z*b))/z by field_simp; ring,abs_div,
    div_le_iff₀ (abs_pos.mpr p),mul_right_comm,← sq,sq_abs]
  exact h z

theorem branch {g : ℝ} (hg : 0 < g) (n : Gap M) :
    ∃ f : ℝ → ℝ, f 0 = bulkEnergy g n.val ∧ HasDerivAt f (shift g n.val) 0 ∧
      ∀ z, Level M g z (f z) ∧
        |f z - forecast g z n.val| ≤ z^2 * magnitude (remainder g n) := by
  choose f hf using fun z => band_bound hg z n
  have a := derivative_bound (f := f) (a := bulkEnergy g n.val) (b := shift g n.val)
    (C := magnitude (remainder g n)) (fun z => (hf z).2)
  exact ⟨f,a.1,a.2,hf⟩

end
end Theory.PlaneWave.Modes
