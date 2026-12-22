import physics.CHSHLocal

/-!
# Fixing the sign and measurement axes of the extracted qubits
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

/-- s = sin(π/8), t = cos(π/8), specified algebraically. -/
def s : ℝ := √((1-r)/2)
def t : ℝ := (1+2*r)*s

theorem circle : s^2 + t^2 = 1 := by
  rw [t,mul_pow,← one_add_mul,s,Real.sq_sqrt (by linarith [r_le])]
  linear_combination (-2*r) * r_sq

theorem turn_s : (s:ℂ) = c * (t-s) := by
  unfold c t
  push_cast
  have hc : (r:ℂ)*(r:ℂ) = 1/2 := c_sq
  linear_combination (-2 * (s:ℂ)) * hc

theorem turn_t : (t:ℂ) = c * (t+s) := by
  unfold c t
  push_cast
  have hc : (r:ℂ)*(r:ℂ) = 1/2 := c_sq
  linear_combination (-2 * (s:ℂ)) * hc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem rotation_norm (x y : H) :
    ‖(t:ℂ) • y - (s:ℂ) • x‖^2 + ‖(t:ℂ) • x + (s:ℂ) • y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ)]
  simp only [norm_smul,norm_real,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_left,
    inner_smul_right,conj_ofReal,RCLike.re_to_complex,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero]
  have h : (⟪y,x⟫_ℂ).re = (⟪x,y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [h]
  linear_combination (‖x‖^2 + ‖y‖^2)*circle

def turn : Bit H →ₗᵢ[ℂ] Bit H where
  toFun u := pair ((t:ℂ) • u.snd - (s:ℂ) • u.fst) ((t:ℂ) • u.fst + (s:ℂ) • u.snd)
  map_add' x y := by apply ext <;> simp <;> module
  map_smul' d x := by apply ext <;> simp <;> module
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (sq_pair _ _).trans ((rotation_norm x.fst x.snd).trans
      (WithLp.prod_norm_sq_eq_of_L2 x).symm)

theorem turn_apply (u : Bit H) :
    turn u = pair ((t:ℂ) • u.snd - (s:ℂ) • u.fst) ((t:ℂ) • u.fst + (s:ℂ) • u.snd) := rfl

theorem turn_turn (u : Bit H) : turn (turn u) = u := by
  have h : (s:ℂ)^2 + (t:ℂ)^2 = 1 := by exact_mod_cast circle
  apply ext <;> simp only [turn_apply,fst_pair,snd_pair] <;> match_scalars <;>
    first | ring1 | linear_combination h

theorem turn_z (u : Bit H) :
    turn (zGate u) = -(c • (zGate (turn u) + xGate (turn u))) := by
  apply ext <;> simp [turn_apply,z_apply,x_apply] <;> match_scalars <;>
    first | linear_combination turn_s | linear_combination -turn_s |
      linear_combination turn_t | linear_combination -turn_t

theorem turn_x (u : Bit H) :
    turn (xGate u) = -(c • (zGate (turn u) - xGate (turn u))) := by
  apply ext <;> simp [turn_apply,z_apply,x_apply] <;> match_scalars <;>
    first | linear_combination turn_s | linear_combination -turn_s |
      linear_combination turn_t

end
end Theory.Rigidity
