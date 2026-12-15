import FromAxioms.DiagonalEnergy
import FromAxioms.QuantumField

/-!
# Time evolution for a possibly unbounded diagonal Hamiltonian

Finite sums of occupation vectors approximate each orbit uniformly for all
real times. For states in the energy domain this works for their derivatives
as well, giving the Schrödinger equation in the Hilbert norm.
-/

namespace FromAxioms.FockMotion

open DiagonalEnergy QuantumField Complex Filter Topology
noncomputable section

variable {J : Type*} (E : J → ℝ)

def rotate (t : ℝ) (f : Space J) : Space J :=
  ⟨fun j => phase (t * (-E j)) * f j, f.property.mono' fun j => by
    simp only [norm_mul, norm_phase, one_mul, le_refl]⟩

theorem rotate_apply (t : ℝ) (f : Space J) (j : J) :
    rotate E t f j = phase (t * (-E j)) * f j := rfl

theorem rotate_add (t u : ℝ) (f : Space J) :
    rotate E (t + u) f = rotate E t (rotate E u f) := by
  apply lp.ext
  funext j
  simp only [rotate_apply, add_mul, phase_add, mul_assoc]

theorem rotate_zero (f : Space J) : rotate E 0 f = f := by
  apply lp.ext
  funext j
  simp [rotate_apply, phase]

/-- Multiplication by exp(−itE) on all square-summable states. -/
def flow (t : ℝ) : Space J ≃ₗᵢ[ℂ] Space J where
  toFun := rotate E t
  invFun := rotate E (-t)
  left_inv f := by rw [← rotate_add, neg_add_cancel, rotate_zero]
  right_inv f := by rw [← rotate_add, add_neg_cancel, rotate_zero]
  map_add' _ _ := lp.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := lp.ext (funext fun _ => mul_left_comm _ _ _)
  norm_map' f := by
    change ‖rotate E t f‖ = ‖f‖
    apply le_antisymm <;> apply lp.norm_mono (by norm_num) <;>
      intro i <;> simp only [rotate_apply, norm_mul, norm_phase, one_mul, le_refl]

theorem flow_apply (t : ℝ) (f : Space J) (j : J) :
    flow E t f j = phase (t * (-E j)) * f j := rfl

theorem zero_time (f : Space J) : flow E 0 f = f := rotate_zero E f

theorem add_time (t u : ℝ) (f : Space J) :
    flow E (t + u) f = flow E t (flow E u f) := rotate_add E t u f

theorem domain_invariant (t : ℝ) (f : (energy E).domain) :
    flow E t f.val ∈ (energy E).domain := by
  change Memℓp (fun j => (E j : ℂ) * flow E t f.val j) 2
  simp_rw [flow_apply, mul_left_comm (E _ : ℂ)]
  exact (flow E t (energy E f)).property

theorem intertwine (t : ℝ) (f : (energy E).domain) :
    energy E ⟨flow E t f.val, domain_invariant E t f⟩ = flow E t (energy E f) := by
  apply lp.ext
  funext j
  simp only [DiagonalEnergy.apply, flow_apply, mul_left_comm]

section
variable [DecidableEq J]

theorem on_ket (t : ℝ) (j : J) (z : ℂ) :
    flow E t (ket j z) = phase (t * (-E j)) • ket j z := by
  apply lp.ext
  funext i
  by_cases h : i = j
  · subst i
    rfl
  · simp [flow_apply, ket, lp.single_apply, Pi.single_eq_of_ne h]

theorem uniform (f : Space J) :
    TendstoUniformly (fun (s : Finset J) (t : ℝ) =>
      ∑ j ∈ s, phase (t * (-E j)) • ket j (f j)) (fun t => flow E t f) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have lim : Tendsto (fun s : Finset J => ∑ j ∈ s, ket j (f j)) atTop (𝓝 f) :=
    lp.hasSum_single (by simp) f
  filter_upwards [Metric.tendsto_nhds.mp lim ε hε] with s hs t
  simp_rw [← on_ket, ← map_sum, (flow E t).isometry.dist_eq, dist_comm f]
  exact hs

end

theorem strong_continuity (f : Space J) : Continuous (fun t => flow E t f) := by
  classical
  apply (uniform E f).continuous
  apply Eventually.frequently
  filter_upwards with s
  unfold phase
  fun_prop

theorem ket_mul [DecidableEq J] (j : J) (c z : ℂ) :
    ket j (c * z) = c • ket j z := by
  apply lp.ext
  funext i
  by_cases h : i = j
  · subst i
    simp [ket]
  · simp [ket, lp.single_apply, Pi.single_eq_of_ne h]

/-- The unbounded Hamiltonian generates the unitary group on its full domain. -/
theorem schrodinger (f : (energy E).domain) (t : ℝ) :
    HasDerivAt (fun u => flow E u f.val) (-I • flow E t (energy E f)) t := by
  classical
  rw [← map_smul]
  refine hasDerivAt_of_tendstoUniformly (uniform E (-I • energy E f)) ?_
    (uniform E f.val).tendsto_at t
  filter_upwards with s u
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  have h := phase_derivative ((hasDerivAt_id' u).mul_const (-E j))
  apply (h.smul_const (ket j (f.val j))).congr_deriv
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, DiagonalEnergy.apply, ket_mul,
    smul_smul, one_mul, ofReal_neg]
  congr 1
  ring

end
end FromAxioms.FockMotion
