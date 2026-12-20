import math.BMNModesIteration

/-!
# An explicit second-order trial vector for the pair Hamiltonian
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Matrix WithLp
variable {M : ℕ}

def correction (g : ℝ) (n : Gap M) : Line M :=
  fun m => remainder g n m / (bulkEnergy g n.val - bulkEnergy g m.val)

@[simp] theorem correction_diag (g : ℝ) (n : Gap M) : correction g n n = 0 := by
  simp [correction]

theorem correction_eq {g : ℝ} (hg : 0 < g) (n : Gap M) :
    free M g *ᵥ correction g n + remainder g n =
      bulkEnergy g n.val • correction g n + iteration g n.val M • basis n := by
  funext m
  rw [Pi.add_apply,free_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases e : m = n
  · subst m
    simp [iteration_eq hg.le,basis]
  have a : bulkEnergy g n.val - bulkEnergy g m.val ≠ 0 :=
    sub_ne_zero.mpr fun h => e (Fin.ext ((energy_strict hg).injective h).symm)
  rw [basis,Pi.single_eq_of_ne e,mul_zero,add_zero]
  unfold correction
  field_simp
  ring

def trial2 (g z : ℝ) (n : Gap M) := ansatz g z n + z^2 • correction g n

def forecast2 (g z : ℝ) (n : Gap M) :=
  forecast g z n.val + z^2 * iteration g n.val M

def error3 (g : ℝ) (n : Gap M) :=
  scattering M g *ᵥ correction g n - shift g n.val • correction g n -
    iteration g n.val M • column g n

def error4 (g : ℝ) (n : Gap M) := -(iteration g n.val M • correction g n)

theorem residual2 {g : ℝ} (hg : 0 < g) (z : ℝ) (n : Gap M) :
    hamiltonian M g z *ᵥ trial2 g z n - forecast2 g z n • trial2 g z n =
      z^3 • error3 g n + z^4 • error4 g n := by
  have a := eq_add_of_sub_eq (exact_residual hg z n)
  have b := correction_eq hg n
  rw [← eq_sub_iff_add_eq] at b
  rw [trial2,mulVec_add,a,mulVec_smul]
  simp only [hamiltonian,add_mulVec,smul_mulVec,b,forecast2,forecast,ansatz,error3,error4]
  module

theorem magnitude2_ge (g z : ℝ) (n : Gap M) : 1 ≤ magnitude (trial2 g z n) := by
  have a : ‖trial2 g z n n‖ ≤ magnitude (trial2 g z n) :=
    PiLp.norm_apply_le (toLp 2 (trial2 g z n)) n
  simpa only [trial2,Pi.add_apply,unit_entry,Pi.smul_apply,correction_diag,
    smul_zero,add_zero,norm_one] using a

theorem bound2 {g : ℝ} (hg : 0 < g) (z : ℝ) (n : Gap M) :
    ∃ b, Level M g z b ∧ |b-forecast2 g z n| ≤
      |z|^3 * magnitude (error3 g n) + |z|^4 * magnitude (error4 g n) := by
  let u : Vectors M := toLp 2 (trial2 g z n)
  have hu : u ≠ 0 := by
    have h : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one (magnitude2_ge g z n)
    exact norm_pos_iff.mp h
  obtain ⟨b,v,hv,e,q⟩ := spectral_error
    (isSymmetric_toEuclideanLin_iff.mpr (symmetric M hg.le z)) hu (forecast2 g z n)
  refine ⟨b,⟨v.ofLp,fun h => hv (congrArg (toLp 2) h),
    congrArg (fun x : Vectors M => x.ofLp) e⟩,?_⟩
  apply (le_mul_of_one_le_right (abs_nonneg _) (magnitude2_ge g z n)).trans
  change _ ≤ ‖toLp 2 (hamiltonian M g z *ᵥ trial2 g z n -
      forecast2 g z n • trial2 g z n)‖ at q
  rw [residual2 hg] at q
  change _ ≤ ‖z^3 • toLp 2 (error3 g n) + z^4 • toLp 2 (error4 g n)‖ at q
  apply q.trans
  apply (norm_add_le _ _).trans_eq
  simp only [norm_smul,Real.norm_eq_abs,abs_pow,magnitude]


open Filter Topology

theorem from_cubic {f : ℝ → ℝ} {a b c C D : ℝ}
    (h : ∀ z, |f z - (a+z*b + z^2*c)| ≤ |z|^3 * C + |z|^4 * D) :
    f 0 = a ∧ HasDerivAt f b 0 ∧
      Tendsto (fun z => (f z - (a+z*b))/z^2) (𝓝[≠] 0) (𝓝 c) := by
  have r : f 0 = a := by simpa [abs_nonpos_iff,sub_eq_zero] using h 0
  have l : Tendsto (fun z : ℝ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have s : Tendsto (fun z => (f z - (a+z*b))/z^2) (𝓝[≠] 0) (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have u : Tendsto (fun z : ℝ => |z| * C + |z|^2*D) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (l.abs.mul_const C).add ((l.abs.pow 2).mul_const D)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have p : z ≠ 0 := hz
    rw [Real.norm_eq_abs,show (f z-(a+z*b))/z^2-c =
      (f z-(a+z*b+z^2*c))/z^2 by field_simp; ring,abs_div,abs_pow,
      div_le_iff₀ (pow_pos (abs_pos.mpr p) 2)]
    exact (h z).trans_eq (by ring)
  refine ⟨r,hasDerivAt_iff_tendsto_slope_zero.mpr ?_,s⟩
  have u := (l.mul s).const_add b
  rw [zero_mul,add_zero] at u
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have p : z ≠ 0 := hz
  simp only [zero_add,r,smul_eq_mul]
  field_simp
  ring

/-- The quadratic coefficient here is for the finite matrix H₀ + z H₄.
Terms of order z² in the Hamiltonian would contribute separately. -/
theorem branch2 {g : ℝ} (hg : 0 < g) (n : Gap M) :
    ∃ f : ℝ → ℝ, (∀ z, Level M g z (f z)) ∧ f 0 = bulkEnergy g n.val ∧
      HasDerivAt f (shift g n.val) 0 ∧
      Tendsto (fun z => (f z - forecast g z n.val)/z^2) (𝓝[≠] 0)
        (𝓝 (iteration g n.val M)) := by
  choose f hf using fun z => bound2 hg z n
  exact ⟨f,fun z => (hf z).1,from_cubic (C := magnitude (error3 g n))
    (D := magnitude (error4 g n)) (fun z => (hf z).2)⟩

end
end Theory.PlaneWave.Modes
