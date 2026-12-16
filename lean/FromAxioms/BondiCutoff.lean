import FromAxioms.RegulatedAction
import FromAxioms.AdSGravity

/-!
# Extrinsic curvature in the ingoing AdS₃ chart

Use z = 1/r and q = log r. U = ∂ₜP = ∂ₓQ and V = ∂ₓP = ∂ₜQ
need not vanish. On a large, timelike, constant-q surface the outward
unit conormal is a positive multiple of dq. The second fundamental
form on tangent vectors is therefore −n_q Γ^q_ab.
-/

namespace FromAxioms.BondiCutoff
noncomputable section
open CutoffForm YorkMomentum
open scoped Real

variable (P Q U V L z : ℝ)

def f := 1 - 4*P*z^2 + 4*Q^2*z^4
def normal := L / Real.sqrt (f P Q z)
def induced : Form := ![4*P*z^2-1, 2*Q*z^2, 1]

def restrictForm (g : AdSGravity.Mat ℝ) : Form := ![g 0 0,g 0 2,g 2 2]

def second (n : ℝ) (Γ : Fin 3 → AdSGravity.Mat ℝ) : Form :=
  ![-n*Γ 0 1 0,-n*Γ 0 1 2,-n*Γ 2 1 2]

def h := restrictForm (AdSGravity.bulk z⁻¹ P Q L)
def K := second (normal P Q L z) (AdSGravity.symbols z⁻¹ z P Q U 0 V V 0 U)

theorem unit (hl : 0 < L) (hf : 0 < f P Q z) (hz : z ≠ 0) :
    0 < normal P Q L z ∧
      (normal P Q L z)^2 * AdSGravity.bulkInv z⁻¹ z P Q L 1 1 = 1 := by
  have e : AdSGravity.bulkInv z⁻¹ z P Q L 1 1 = f P Q z / L^2 := by
    simp [AdSGravity.bulkInv,AdSGravity.inverse,BTZ.inverse,BTZ.lapseSq,f]
    field_simp
    ring
  rw [e,normal,div_pow,Real.sq_sqrt hf.le]
  exact ⟨by positivity,by field_simp⟩

theorem scale (hz : z ≠ 0) :
    h P Q L z = (L^2/z^2) • induced P Q z := by
  funext i
  fin_cases i <;>
    simp [h,restrictForm,AdSGravity.bulk,AdSGravity.metric,BTZ.metric,induced] <;>
    field_simp

theorem det_induced : det (induced P Q z) = -f P Q z := by
  simp [det,induced,f]
  ring

theorem det_scale (s : ℝ) (a : Form) : det (s • a) = s^2 * det a := by
  simp only [det,Pi.smul_apply,smul_eq_mul]
  ring

theorem timelike (hl : 0 < L) (hf : 0 < f P Q z) (hz : z ≠ 0) : det (h P Q L z) < 0 := by
  rw [scale _ _ _ _ hz,det_scale,det_induced]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

theorem second_eq (hf : 0 < f P Q z) (hz : z ≠ 0) :
    K P Q U V L z =
      (L * Real.sqrt (f P Q z) / z^2) • (![(-1:ℝ),0,1] : Form) -
      (2 * L * z / Real.sqrt (f P Q z)) • ![U,V,U] := by
  have hs := Real.sqrt_pos_of_pos hf
  funext i
  fin_cases i <;> simp [K,second,normal,AdSGravity.symbols] <;> field_simp <;>
    rw [Real.sq_sqrt hf.le,f] <;> ring

/-- Rationalize the cancellation between K and the counterterm before
passing to the limit. This expression is regular even at z = 0. -/
def shift := (-4*P + 4*Q^2*z^2) / (Real.sqrt (f P Q z) + 1)

def finite : Form :=
  L • ![-shift P Q z - 4*P, -2*Q, shift P Q z] -
    (2 * L * z / Real.sqrt (f P Q z)) • ![U,V,U]

theorem rationalize (hf : 0 < f P Q z) :
    Real.sqrt (f P Q z) = 1 + z^2 * shift P Q z := by
  have hs := Real.sqrt_pos_of_pos hf
  have e := Real.sq_sqrt hf.le
  conv_rhs at e => rw [f]
  unfold shift
  field_simp
  linarith

theorem finite_eq (hl : 0 < L) (hf : 0 < f P Q z) (hz : z ≠ 0) :
    difference L (h P Q L z) (K P Q U V L z) = finite P Q U V L z := by
  rw [difference,second_eq _ _ _ _ _ _ hf hz,scale _ _ _ _ hz,finite,sub_right_comm]
  congr 1
  rw [rationalize _ _ _ hf]
  funext i
  fin_cases i <;> simp [induced] <;> field_simp <;> ring

end
end FromAxioms.BondiCutoff
