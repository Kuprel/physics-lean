import math.NeutralDecay
import math.Soft

/-!
# Low-momentum charged-current exchange

Read the vertex from the weak connection. Invert the Proca
symbol, including its longitudinal part, and take small transfer
at fixed test currents. The conventional V−A current is twice
the current of a left Weyl field.
-/
namespace Theory.MuonDecay
open Filter GaugeMasses
open scoped Topology
noncomputable section

abbrev Four := Fin 4 → ℝ
abbrev Current := Fin 4 → ℂ

def pair (p q : Four) : ℝ := -Soft.dot p q

theorem minkowski (p q : Four) :
    pair p q = p 0*q 0 - p 1*q 1 - p 2*q 2 - p 3*q 3 := by
  rw [pair,Soft.dot_eq]
  ring

def innerC (p q : Current) := p 0*q 0 - p 1*q 1 - p 2*q 2 - p 3*q 3

def plus (x y : ℝ) := ((x:ℂ) - Complex.I*y)/Real.sqrt 2

def vertex (g : ℝ) := g / Real.sqrt 2

private theorem two : (Real.sqrt 2 : ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem charged (g x y w : ℝ) :
    weak g x y w 0 1 = (vertex g : ℂ) * plus x y ∧
    weak g x y w 1 0 = (vertex g : ℂ) * star (plus x y) := by
  simp only [weak,vertex,plus,Complex.ofReal_div,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Complex.star_def,map_div₀,map_sub,map_mul,Complex.conj_ofReal,
    Complex.conj_I,neg_mul,sub_neg_eq_add,div_mul_div_comm,← sq (Real.sqrt 2 : ℂ),two]
  all_goals simp

def symbol (M : ℝ) (q X : Current) :=
  ((M:ℂ)^2 - innerC q q) • X + innerC q X • q

def propagate (M : ℝ) (q J : Current) :=
  ((M:ℂ)^2 - innerC q q)⁻¹ • (J - (innerC q J / (M:ℂ)^2) • q)

theorem longitudinal {M : ℝ} (hM : M ≠ 0) (q J : Current)
    (h : (M:ℂ)^2 - innerC q q ≠ 0) :
    innerC q (propagate M q J) = innerC q J / (M:ℂ)^2 := by
  have aux (a b : ℂ) :
      innerC q (a • (J - b • q)) = a * (innerC q J - b * innerC q q) := by
    simp only [innerC,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [propagate,aux]
  have hn := Complex.ofReal_ne_zero.mpr hM
  field_simp

theorem inverse {M : ℝ} (hM : M ≠ 0) (q J : Current)
    (h : (M:ℂ)^2 - innerC q q ≠ 0) :
    symbol M q (propagate M q J) = J := by
  rw [symbol,longitudinal hM _ _ h,propagate,smul_smul,mul_inv_cancel₀ h,one_smul,
    sub_add_cancel]

def exchange (g M : ℝ) (q J K : Current) :=
  (vertex g:ℂ)^2 * innerC K (propagate M q J)

def GF (g M : ℝ) := Real.sqrt 2 * (g^2/(8*M^2))

theorem matching (g M : ℝ) : GF g M / Real.sqrt 2 = g^2/(8*M^2) := by
  rw [GF,mul_div_cancel_left₀ _ (by positivity)]

theorem from_vev {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) :
    GF g (mW g v) = NeutralDecay.fermi v := by
  unfold GF mW NeutralDecay.fermi
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem contact (g M : ℝ) (J K : Current) :
    exchange g M 0 J K =
      ((GF g M / Real.sqrt 2 : ℝ) : ℂ) * innerC ((2:ℂ) • K) ((2:ℂ) • J) := by
  rw [exchange,matching]
  have e : ∀ X, innerC 0 X = 0 := fun X => by simp [innerC]
  rw [propagate,e,sub_zero,smul_zero,sub_zero]
  simp only [vertex,Complex.ofReal_div,div_pow,two,innerC,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem low_energy (g : ℝ) {M : ℝ} (hM : M ≠ 0) (J K : Current) :
    Tendsto (fun q => exchange g M q J K) (𝓝 0)
      (𝓝 (((GF g M / Real.sqrt 2 : ℝ) : ℂ) * innerC ((2:ℂ) • K) ((2:ℂ) • J))) := by
  rw [← contact]
  change ContinuousAt (fun q => exchange g M q J K) 0
  have hn : (M:ℂ)^2 - innerC 0 0 ≠ 0 := by simp [innerC,hM]
  have hp : ContinuousAt (fun q => ((M:ℂ)^2 - innerC q q)⁻¹) 0 := by
    exact (show ContinuousAt (fun q => (M:ℂ)^2 - innerC q q) 0 from
      by unfold innerC; fun_prop).inv₀ hn
  have hu : ContinuousAt (fun q => propagate M q J) 0 := hp.smul
    (show ContinuousAt (fun q => J - (innerC q J / (M:ℂ)^2) • q) 0 by
      unfold innerC; fun_prop)
  have hc : Continuous (fun X : Current => (vertex g:ℂ)^2 * innerC K X) := by
    unfold innerC
    fun_prop
  exact hc.continuousAt.comp hu

end
end Theory.MuonDecay
