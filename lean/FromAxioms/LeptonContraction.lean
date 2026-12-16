import FromAxioms.LeptonTrace

/-!
# Pairing the spin-summed tensors against the exchanged photon
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset

theorem contract_second (a b : Four) (m : ℂ) (x y : Four) :
    (∑ j, sign j * g (unit j) y * bilinear a b m x (unit j)) = bilinear a b m x y := by
  have he (j : Fin 4) : sign j * g (unit j) y * bilinear a b m x (unit j) =
      g x a * (sign j * g (unit j) y * g (unit j) b) +
      g x b * (sign j * g (unit j) y * g (unit j) a) -
      (g a b + m^2) * (sign j * g (unit j) y * g (unit j) x) := by
    rw [bilinear,sym x (unit j)]
    ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,contracted]
  rw [bilinear,sym y x]

theorem contract_first (a b : Four) (m : ℂ) (x y : Four) :
    (∑ i, sign i * g (unit i) x * bilinear a b m (unit i) y) = bilinear a b m x y := by
  have he (p q) : bilinear a b m p q = bilinear a b m q p := by
    rw [bilinear,bilinear,sym p q]
    ring
  simp_rw [he (unit _) y]
  rw [contract_second,he]

theorem metric_trace (a b : Four) (m : ℂ) :
    (∑ i, sign i * bilinear a b m (unit i) (unit i)) = -2*g a b - 4*m^2 := by
  have he (i : Fin 4) : sign i * bilinear a b m (unit i) (unit i) =
      2 * (sign i * g (unit i) a * g (unit i) b) - (g a b+m^2) := by
    rw [bilinear,metric,if_pos rfl]
    linear_combination -(g a b+m^2) * sign_sq i
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,contracted,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def pair (a b c d : Four) (m : ℂ) :=
  ∑ i, sign i * ∑ j, sign j * tensor a b 0 i j * tensor c d m i j


theorem pair_value (a b c d : Four) (m : ℂ) :
    pair a b c d m = 32*(g a c*g b d + g a d*g b c + m^2*g a b) := by
  let B := bilinear c d m
  have he (i j : Fin 4) : sign j * tensor a b 0 i j * tensor c d m i j =
      16 * (g (unit i) a * (sign j * g (unit j) b * B (unit i) (unit j)) +
        g (unit i) b * (sign j * g (unit j) a * B (unit i) (unit j)) -
        g a b * (sign j * g (unit j) (unit i) * B (unit i) (unit j))) := by
    rw [tensor_value,tensor_value,bilinear,sym (unit i) (unit j)]
    unfold B
    ring
  have hf (i : Fin 4) : sign i * ∑ j, sign j * tensor a b 0 i j * tensor c d m i j =
      16 * (sign i * g (unit i) a * B (unit i) b +
        sign i * g (unit i) b * B (unit i) a - g a b * (sign i * B (unit i) (unit i))) := by
    simp only [he,B,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,contract_second]
    ring
  simp only [pair,hf,B,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    contract_first,metric_trace]
  rw [bilinear,bilinear,sym b a]
  ring


end
end FromAxioms.LeptonScattering
