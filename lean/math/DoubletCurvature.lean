import math.DoubletFrames

/-!
# Curvature acting on the twisted spinor

The upper chiral block splits into a scalar and a traceless matrix.
The zeroth order term has eigenvalues zero, four and three on the
scalar, traceless and lower blocks respectively.
-/
namespace Theory.Doublet
open Matrix FrameCalculus
open QEDLoop (γ twist)
open scoped Matrix.Norms.L2Operator
noncomputable section

def potential (v : V) : V :=
  !![2*(v 0 0 - v 1 1), 4*v 0 1;
     4*v 1 0, 2*(v 1 1 - v 0 0);
     3*v 2 0, 3*v 2 1;
     3*v 3 0, 3*v 3 1]

theorem form (v : V) :
    v = !![v 0 0,v 0 1;v 1 0,v 1 1;v 2 0,v 2 1;v 3 0,v 3 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 1800000 in
theorem contraction (v : V) : -twist (curvature v) = potential v := by
  unfold potential
  conv_lhs => rw [form v]
  norm_num [twist,Fin.sum_univ_four,curvature,gauge_entries,vertical,γ,QEDLoop.factor,
    Soft.gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3,Matrix.smul_mul,Matrix.mul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def symbol (z : I₄ → ℂ) : V := ∑ i, γ i * (z i • seed)

theorem symbol_entries (z : I₄ → ℂ) : symbol z =
    !![0,0;0,0;
       -Complex.I*z 0+z 3,z 1-Complex.I*z 2;
       z 1+Complex.I*z 2,-Complex.I*z 0-z 3] := by
  norm_num [symbol,Fin.sum_univ_four,γ,QEDLoop.factor,seed,Soft.gam,Soft.g0,Soft.g1,
    Soft.g2,Soft.g3,Matrix.smul_mul,Matrix.mul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem symbol_injective {z : I₄ → ℂ} (h : symbol z = 0) : ∀ i, z i = 0 := by
  rw [symbol_entries] at h
  have a := congrArg (fun v : V => v 2 0) h
  have b := congrArg (fun v : V => v 2 1) h
  have c := congrArg (fun v : V => v 3 0) h
  have d := congrArg (fun v : V => v 3 1) h
  simp at a b c d
  intro i
  fin_cases i
  · change z 0 = 0
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -(a+d)/2
  · change z 1 = 0
    linear_combination (b+c)/2
  · change z 2 = 0
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (c-b)/2
  · change z 3 = 0
    linear_combination (a-d)/2

end
end Theory.Doublet
