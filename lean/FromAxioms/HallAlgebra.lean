import FromAxioms.BandInverse

/-!
# Linear response of a separated occupied band

The coefficient X of a slowly driven density matrix obeys two linear
equations. Differentiating the projector constraint removes the diagonal
blocks. The von Neumann equation fixes the off-diagonal blocks by
[H,X] = i ∂₂P. No individual eigenvectors inside the band are required.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Point := ℝ × ℝ
def ex : Point := (1,0)
def ey : Point := (0,1)

def bracket (A B : M n) := A*B - B*A

def trCL (n : ℕ) : M n →L[ℝ] ℂ := (traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap

theorem tr_apply (A : M n) : trCL n A = trace A := rfl

theorem cyclic (A B C : M n) : trace (bracket A B * C) = trace (A * bracket B C) := by
  simp only [bracket,sub_mul,mul_sub,trace_sub]
  rw [trace_mul_cycle B A C,trace_mul_cycle C B A,Matrix.mul_assoc,Matrix.mul_assoc]

theorem off_twice {P X : M n} (hp : P*P = P) (hx : D P X = 0) :
    bracket P (bracket P X) = X := by
  rw [D_apply,sub_eq_zero] at hx
  have h := congrArg (fun Y => P*Y) hx
  simp only [mul_add,← mul_assoc,hp] at h
  have he : P*X*P = 0 := by rwa [add_eq_left] at h
  simp only [bracket,mul_sub,sub_mul,← mul_assoc,hp,he,sub_zero,zero_sub,sub_neg_eq_add]
  rw [Matrix.mul_assoc X P P,hp,hx]

theorem swap_bracket {H P : M n} (hc : H*P = P*H) (X : M n) :
    bracket H (bracket P X) = bracket P (bracket H X) := by
  have hl (Y : M n) : H*(P*Y) = P*(H*Y) := by rw [← mul_assoc,hc,mul_assoc]
  simp only [bracket,mul_sub,sub_mul,mul_assoc,hc,hl]
  abel

structure Response (H P Y X : M n) : Prop where
  off : D P X = 0
  drive : bracket H X = Complex.I • Y

def solve (H P Y : M n) := (T H P).inverse (Complex.I • Y)

theorem solve_eq {H P Y : M n} (h : Band H P) (hy : D P Y = 0) :
    Response H P Y (solve H P Y) := by
  have hd : D P (Complex.I • Y) = 0 := by
    rw [D_apply,Matrix.mul_smul,Matrix.smul_mul,← smul_add,← smul_sub,← D_apply,hy,smul_zero]
  exact ⟨(h.solve hd (h.invertible.inverse_apply_eq.mp rfl).symm).1,
    (h.solve hd (h.invertible.inverse_apply_eq.mp rfl).symm).2⟩

theorem Response.unique {H P Y X : M n} (h : Band H P) (hr : Response H P Y X) :
    X = solve H P Y := by
  unfold solve
  symm
  apply h.invertible.inverse_apply_eq.mpr
  rw [T_apply,off_apply,interchange h.comm,hr.off,map_zero,map_zero,sub_zero,zero_add]
  exact hr.drive.symm

theorem response_trace {H P X V Z Y : M n} (h : Band H P) (hr : Response H P Y X)
    (hx : bracket V P = bracket Z H) :
    trace (X * V) = -Complex.I * trace (P * bracket Z Y) := by
  calc
    _ = trace (bracket P (bracket P X) * V) := by rw [off_twice h.idem hr.off]
    _ = trace (bracket P X * bracket V P) := by rw [cyclic,← cyclic _ V P,trace_mul_comm P]
    _ = trace (bracket H (bracket P X) * Z) := by
      rw [hx,cyclic H,trace_mul_comm H,cyclic (bracket P X) Z H]
    _ = trace (P * bracket (Complex.I • Y) Z) := by rw [swap_bracket h.comm,hr.drive,cyclic]
    _ = _ := by
      simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,mul_sub,trace_sub,trace_smul,smul_eq_mul]
      ring


/-- The two residuals vanish to first order in the driving strength. -/
def LinearResponse (H Y : M n) (ρ : ℝ → M n) : Prop :=
  HasDerivAt (fun t => ρ t * ρ t - ρ t) 0 0 ∧
  HasDerivAt (fun t => bracket H (ρ t) - t • (Complex.I • Y)) 0 0

theorem linearized {H P Y X : M n} {ρ : ℝ → M n} (hp : ρ 0 = P)
    (hd : HasDerivAt ρ X 0) : LinearResponse H Y ρ ↔ Response H P Y X := by
  have h₁ : HasDerivAt (fun t => ρ t * ρ t - ρ t) (D P X) 0 := by
    simpa only [hp,add_comm (X*P),D_apply] using! (hd.mul hd).sub hd
  have h₂ : HasDerivAt (fun t => bracket H (ρ t) - t • (Complex.I • Y))
      (bracket H X - Complex.I • Y) 0 := by
    simpa only [one_smul,bracket] using!
      (((hd.const_mul H).sub (hd.mul_const H)).sub
        ((hasDerivAt_id' (0:ℝ)).smul_const (Complex.I • Y)))
  constructor
  · exact fun h => ⟨h₁.unique h.1,sub_eq_zero.mp (h₂.unique h.2)⟩
  · intro h
    rw [h.off] at h₁
    rw [h.drive,sub_self] at h₂
    exact ⟨h₁,h₂⟩

theorem trial {H P Y : M n} (h : Band H P) (hy : D P Y = 0) :
    LinearResponse H Y (fun t : ℝ => P + t • solve H P Y) := by
  have hd : HasDerivAt (fun t : ℝ => P + t • solve H P Y) (solve H P Y) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (solve H P Y)).const_add P)
  exact (linearized (by simp : P + (0:ℝ) • solve H P Y = P) hd).mpr (solve_eq h hy)


end
end FromAxioms.Hall
