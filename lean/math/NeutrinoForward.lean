import math.MuonSpinors

/-!
# Coherent forward scattering from electrons

Use the low-energy charged-current amplitude. Reorder the electron
and neutrino fields with a fermionic minus sign. Sum over the
two rest electron spinors with weight 1/2 and relativistic
normalization 1/(2m). Only the electron flavour has this channel.
-/
namespace Theory.Neutrino
open Matrix MuonDecay
open WeakDoublet (Vec)
open scoped ComplexConjugate
noncomputable section

def potential (G n : ℝ) := Real.sqrt 2 * G * n

def forward (G n m : ℝ) (x y : Vec) :=
  -(n:ℂ) * (∑ i, MuonDecay.amplitude G x ((incoming m).col i) ((incoming m).col i) y) /
    (4 * (m:ℂ))

theorem electron_average {m : ℝ} (hm : 0 < m) (x y : Vec) :
    (∑ i, conj (wedge x ((incoming m).col i)) * wedge ((incoming m).col i) y) =
      -(m:ℂ) * (star x ⬝ᵥ y) := by
  have e : (Real.sqrt m : ℂ)^2 = (m:ℂ) := by exact_mod_cast Real.sq_sqrt hm.le
  simp [wedge,incoming,dotProduct,Fin.sum_univ_two]
  linear_combination -(conj (x 0)*y 0 + conj (x 1)*y 1) * e

theorem charged_potential {m : ℝ} (hm : 0 < m) (G n : ℝ) (x y : Vec) :
    forward G n m x y = (potential G n:ℂ) * (star x ⬝ᵥ y) := by
  have ht : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have he : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have f (i : Fin 2) : MuonDecay.amplitude G x ((incoming m).col i) ((incoming m).col i) y =
      (8:ℂ) * ((G / Real.sqrt 2:ℝ):ℂ) *
        (conj (wedge x ((incoming m).col i)) * wedge ((incoming m).col i) y) := by
    rw [factor,mul_assoc]
  unfold forward
  simp_rw [f,← Finset.mul_sum,electron_average hm]
  unfold potential
  push_cast
  field_simp
  rw [ht]
  ring

theorem from_exchange {m : ℝ} (hm : 0 < m) (g M n : ℝ) (x y : Vec) :
    -(n:ℂ) * (∑ i, exchange g M 0 (current ((incoming m).col i) y)
      (current x ((incoming m).col i))) / (4 * (m:ℂ)) =
      (potential (GF g M) n:ℂ) * (star x ⬝ᵥ y) := by
  simp_rw [contact]
  exact charged_potential hm _ _ _ _

end
end Theory.Neutrino
