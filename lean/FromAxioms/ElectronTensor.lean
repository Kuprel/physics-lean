import FromAxioms.ElectronExchange

/-!
# Two massive electron lines in the squared tree amplitude

Both spin sums on an electron line have the same mass sign. The
mass parameter in the pair-production tensor is used only through
its square after taking the trace.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset

def electron (a b : Four) (m : ℂ) (i j : Fin 4) :=
  trace (leg a m * γ i * leg b m * γ j)

theorem electron_tensor (a b : Four) (m : ℂ) (i j : Fin 4) :
    electron a b m i j = tensor a b (I*m) i j := by
  rw [tensor_value,bilinear,mul_pow,Complex.I_sq]
  simp only [electron,γ,leg,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_smul,trace_add,smul_eq_mul,trace_four,trace_three,trace_two,
    sym a (unit i),sym a (unit j),sym b (unit j)]
  ring

theorem electron_split (a b : Four) (m : ℂ) (i j : Fin 4) :
    electron a b m i j = tensor a b 0 i j + 4*m^2*g (unit i) (unit j) := by
  rw [electron_tensor,tensor_value,tensor_value,bilinear,bilinear,mul_pow,Complex.I_sq]
  ring

def parallelTrace (a b c d : Four) (m : ℂ) :=
  ∑ i, sign i * ∑ j, sign j * electron c a m i j * electron d b m i j

theorem parallel_value (a b c d : Four) (m : ℂ) :
    parallelTrace a b c d m =
      32*(g a b*g c d + g a d*g c b - m^2*(g c a+g d b) + 2*m^4) := by
  have he (i j : Fin 4) : sign j * electron c a m i j * electron d b m i j =
      sign j * tensor c a 0 i j * tensor d b (I*m) i j +
      if i = j then 16*m^2*bilinear d b (I*m) (unit i) (unit i) else 0 := by
    rw [electron_split,electron_tensor,metric]
    split
    · subst j
      rw [tensor_value d]
      linear_combination 16*m^2*bilinear d b (I*m) (unit i) (unit i) * sign_sq i
    · ring
  have hf : parallelTrace a b c d m = pair c a d b (I*m) +
      16*m^2*(∑ i, sign i * bilinear d b (I*m) (unit i) (unit i)) := by
    simp only [parallelTrace,he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,mul_add,pair,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hf,pair_value,metric_trace,mul_pow,Complex.I_sq]
  ring


end
end FromAxioms.LeptonScattering
