import math.GraphThermodynamics
import math.QuantumField

/-!
# Electrostatic energy, heat decay and massive field frequencies

Use the positive graph Laplacian ∂∂ᵀ. Its quadratic form is the electric
energy of a gradient. Adding m² produces the spring matrix of a scalar
field. Each mode has heat decay rate ω² − m², exactly its Dirichlet energy.
-/

namespace Theory.FluxGraph
noncomputable section
open Matrix QuantumField
variable {V E : Type*} [DecidableEq V] [Fintype E] (G : FluxGraph V E)

def stiffness (m : ℝ) : Matrix V V ℝ :=
  m^2 • (1 : Matrix V V ℝ) + G.incidenceᵀ * G.incidence

variable [Fintype V]

theorem stiffness_apply (m : ℝ) (u : V → ℝ) :
    G.stiffness m *ᵥ u = m^2 • u + G.laplace u := by
  rw [stiffness, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    incidence_grad, incidence_boundary, laplace]

theorem massive_pos {m : ℝ} (hm : m ≠ 0) : (G.stiffness m).PosDef := by
  apply (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hm)).add_posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self G.incidence

structure Modes (m : ℝ) where
  O : Matrix V V ℝ
  ω : V → ℝ
  left : Oᵀ * O = 1
  right : O * Oᵀ = 1
  positive : ∀ k, 0 < ω k
  spectral : G.stiffness m = O * Matrix.diagonal (fun k => (ω k)^2) * Oᵀ

theorem modes_exist {m : ℝ} (hm : m ≠ 0) : Nonempty (G.Modes m) := by
  obtain ⟨O,ω,l,r,h,s⟩ := normal_modes_exist _ (G.massive_pos hm)
  exact ⟨O,ω,l,r,h,s⟩

namespace Modes
variable {G} {m : ℝ} (M : G.Modes m)

def profile (k x : V) := M.O x k

def decay (k : V) := (M.ω k)^2 - m^2

theorem unit (k : V) : ∑ x, (M.profile k x)^2 = 1 := by
  simpa [profile, Matrix.mul_apply, sq] using congrArg (fun A => A k k) M.left

theorem eigen (k x : V) : G.laplace (M.profile k) x = M.decay k * M.profile k x := by
  have h : G.stiffness m * M.O = M.O * diagonal (fun k => (M.ω k)^2) := by
    rw [M.spectral, Matrix.mul_assoc, M.left, Matrix.mul_one]
  have e := congrArg (fun A => A x k) h
  change (G.stiffness m *ᵥ M.profile k) x = (M.O * diagonal (fun j => (M.ω j)^2)) x k at e
  rw [stiffness_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_diagonal] at e
  unfold decay profile at *
  linarith

theorem dirichlet (k : V) : M.decay k = ∑ e, (G.grad (M.profile k) e)^2 := by
  rw [← G.energy]
  simp_rw [M.eigen, mul_left_comm (M.profile k _) (M.decay k), ← sq]
  rw [← Finset.mul_sum, M.unit, mul_one]

theorem lower (k : V) : |m| ≤ M.ω k := by
  have h : 0 ≤ M.decay k := M.dirichlet k ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold decay at h
  nlinarith [M.positive k, sq_abs m, abs_nonneg m]

/-- Some mode has nonzero overlap with the constant profile. -/
theorem zero_mode [Nonempty V] : ∃ k, M.ω k = |m| := by
  have exists_mode : ∃ k, ∑ x, M.profile k x ≠ 0 := by
    by_contra! h
    have hz : M.Oᵀ *ᵥ (1 : V → ℝ) = 0 := by
      funext k
      simpa [mulVec, dotProduct, profile] using h k
    have bad := congrArg (fun v => M.O *ᵥ v) hz
    rw [mulVec_mulVec, M.right, one_mulVec, mulVec_zero] at bad
    exact one_ne_zero bad
  obtain ⟨k,hk⟩ := exists_mode
  have ht := G.total (G.grad (M.profile k))
  change ∑ x, G.laplace (M.profile k) x = 0 at ht
  simp_rw [M.eigen] at ht
  rw [← Finset.mul_sum] at ht
  have hd := (mul_eq_zero.mp ht).resolve_right hk
  unfold decay at hd
  exact ⟨k,by nlinarith [M.positive k,sq_abs m,abs_nonneg m]⟩

def heat (k : V) (t : ℝ) := Real.exp (-M.decay k * t) • M.profile k

theorem heat_solves (k : V) (x : V) (t : ℝ) :
    HasDerivAt (fun s => M.heat k s x) (-G.laplace (M.heat k t) x) t := by
  have scale (c : ℝ) : G.laplace (c • M.profile k) = c • G.laplace (M.profile k) := by
    rw [laplace, laplace, ← incidence_boundary, ← incidence_grad, mulVec_smul, mulVec_smul,
      incidence_grad, incidence_boundary]
  unfold heat
  rw [scale, Pi.smul_apply, M.eigen]
  refine ((((hasDerivAt_id' t).const_mul (-M.decay k)).exp).mul_const (M.profile k x)).congr_deriv ?_
  simp only [smul_eq_mul]
  ring

theorem heat_loss (k : V) (t : ℝ) :
    HasDerivAt (fun s => ∑ x, (M.heat k s x)^2 / 2)
      (-(∑ e, (G.grad (M.heat k t) e)^2)) t :=
  G.heat_rate _ _ fun x => M.heat_solves k x t

end Modes
end
end Theory.FluxGraph
