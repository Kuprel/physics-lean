import math.AxialHeat
import math.TwoQubitGroup

/-!
# Vector and axial Grassmann measures

The barred and unbarred Grassmann integrations each transform by an
inverse determinant. Their vector generators are opposite transposes.
Their axial generators are transposes with the same sign. The two
limits first remove the mode truncation at positive heat time, then
send the heat time to zero.
-/
namespace Theory.Axial
open Matrix Filter Set
open Complex (I)
open scoped Topology Real
noncomputable section

section
variable {n : Type*} [Fintype n] [DecidableEq n]

def jacobian (M N : Matrix n n ℂ) (θ : ℝ) :=
  (NormedSpace.exp ((I*θ) • M)).det⁻¹ * (NormedSpace.exp ((I*θ) • N)).det⁻¹

theorem compute {M N : Matrix n n ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) (θ : ℝ) :
    jacobian M N θ = Complex.exp (-I * (M.trace + N.trace) * θ) := by
  rw [jacobian,TwoQubitGroup.det_exp_smul_hermitian hM,
    TwoQubitGroup.det_exp_smul_hermitian hN,← Complex.exp_neg,← Complex.exp_neg,← Complex.exp_add]
  congr 1
  ring

theorem vector_exact {M : Matrix n n ℂ} (hM : M.IsHermitian) (θ : ℝ) :
    jacobian M (-Mᵀ) θ = 1 := by
  simp [compute hM hM.transpose.neg]

theorem axial_finite {M : Matrix n n ℂ} (hM : M.IsHermitian) (θ : ℝ) :
    jacobian M Mᵀ θ = Complex.exp (-I * (2 * M.trace) * θ) := by
  rw [compute hM hM.transpose,trace_transpose,two_mul]

end

variable {q : ℝ} {F : QEDScattering.Four → Form} {H : Heat q F}

/-- Finite Hermitian compressions of the local insertion. At each positive
heat time their traces converge to the spin trace of the diagonal. -/
structure Compression (H : Heat q F) where
  size : ℕ → ℕ
  M : ∀ n, ℝ → Matrix (Fin (size n)) (Fin (size n)) ℂ
  hermitian : ∀ n t, (M n t).IsHermitian
  trace_limit : ∀ t > 0, Tendsto (fun n => (M n t).trace) atTop (𝓝 (grade (H.diagonal t)))

variable (C : Compression H)

def volumeFactor (t θ : ℝ) :=
  limUnder atTop (fun n => jacobian (C.M n t) (C.M n t)ᵀ θ)

def measure (θ : ℝ) := limUnder (𝓝[>] (0:ℝ)) (fun t => volumeFactor C t θ)

theorem remove_modes {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    volumeFactor C t θ = Complex.exp (-I * (2 * grade (H.diagonal t)) * θ) := by
  apply Tendsto.limUnder_eq
  simp only [axial_finite (C.hermitian _ _)]
  exact ((((C.trace_limit t ht).const_mul 2).const_mul (-I)).mul_const (θ:ℂ)).cexp

/-- With ε⁰¹²³ = 1 the contraction εFF equals eight times the Pfaffian. -/
def density (q : ℝ) (F : Form) := q^2/(16*π^2) * (8 * pf F)

theorem phase_limit (θ : ℝ) :
    Tendsto (fun t => volumeFactor C t θ) (𝓝[>] 0)
      (𝓝 (Complex.exp (-I * density q (F 0) * θ))) := by
  have h := ((((H.local_index).const_mul 2).const_mul (-I)).mul_const (θ:ℂ)).cexp
  have he : 2 * Complex.ofReal (q^2/(4*π^2)*pf (F 0)) = (density q (F 0) : ℂ) := by
    unfold density
    push_cast
    ring
  rw [he] at h
  exact h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (remove_modes C ht θ).symm)

theorem measure_eq (θ : ℝ) :
    measure C θ = Complex.exp (-I * density q (F 0) * θ) :=
  (phase_limit C θ).limUnder_eq

theorem infinitesimal (a : ℂ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (a * θ)) a 0 := by
  have h : HasDerivAt (fun θ : ℝ => (θ:ℂ)) 1 0 := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))
  simpa using (h.const_mul a).cexp

theorem axial_change :
    HasDerivAt (measure C) (-I * density q (F 0)) 0 := by
  rw [show measure C = _ from funext (measure_eq C)]
  exact infinitesimal _

/-- Stationarity under a change of variables, after pulling out the
test function. The classical variation has density div − 2mP. -/
def Ward (div m P : ℝ) :=
  HasDerivAt (fun θ : ℝ =>
    Complex.exp (I * (↑(div-2*m*P : ℝ) : ℂ) * θ) * measure C θ) 0 0

theorem abj {div m P : ℝ} (h : Ward C div m P) :
    div = 2*m*P + q^2/(16*π^2) * (8 * pf (F 0)) := by
  have he := ((infinitesimal (I * (↑(div-2*m*P : ℝ) : ℂ))).fun_mul (axial_change C)).unique h
  simp only [measure_eq,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,one_mul,
    neg_mul,← sub_eq_add_neg,← mul_sub] at he
  have h₁ := Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    Complex.I_ne_zero))
  unfold density at h₁
  linarith

end
end Theory.Axial
