import math.ThermalStress

/-!
# A relative phase is visible in the local stress

The diagonal terms give the two energy weights. The cross term
has the sum of the two frequencies as its coefficient and their
difference as its angular frequency.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

variable {d : ℕ} {i j : Fin d}

def pair (i j : Fin d) (a b : ℂ) : Vector d :=
  fun r => (if r = i then a else 0) + (if r = j then b else 0)

theorem pair_left (h : i ≠ j) (a b : ℂ) : pair i j a b i = a := by simp [pair,h]

theorem pair_right (h : i ≠ j) (a b : ℂ) : pair i j a b j = b := by simp [pair,h.symm]

theorem pair_sum {M : Type} [AddCommMonoid M] (h : i ≠ j) (a b : ℂ)
    (f : Fin d → ℂ → M) (hf : ∀ r, f r 0 = 0) :
    ∑ r, f r (pair i j a b r) = f i a + f j b := by
  rw [← sum_subset (subset_univ ({i,j} : Finset (Fin d))) (by
    intro r _ hr
    simp only [mem_insert,mem_singleton,not_or] at hr
    simp only [pair,ite_eq_right hr.1,ite_eq_right hr.2,zero_add,hf])]
  rw [sum_pair h,pair_left h,pair_right h]

theorem pair_norm (h : i ≠ j) (a b : ℂ) :
    normSq (pair i j a b) = ‖a‖^2 + ‖b‖^2 :=
  pair_sum h a b (fun _ c => ‖c‖^2) (by simp)

theorem weight_real (i : Fin d) (a : ℂ) (x : ℝ) :
    (pairWeight i i:ℂ) * (conj a * a * phase (frequency i.val - frequency i.val) x) =
      ↑(frequency i.val * ‖a‖^2) := by
  simp [Complex.conj_mul',phase,pairWeight]

theorem swapped (i j : Fin d) (a b : ℂ) (x : ℝ) :
    conj b * a * phase (frequency i.val - frequency j.val) x =
      conj (conj a * b * phase (frequency j.val - frequency i.val) x) := by
  rw [map_mul,map_mul,reverse_phase,starRingEnd_self_apply,neg_sub,mul_comm a]

theorem pair_current (h : i ≠ j) (a b : ℂ) (x : ℝ) :
    current (pair i j a b) x =
      (↑(frequency i.val * ‖a‖^2):ℂ) + ↑(frequency j.val * ‖b‖^2) +
      ↑(frequency i.val + frequency j.val) *
        ↑(conj a * b * phase (frequency j.val - frequency i.val) x).re := by
  let f (r s : Fin d) (u v : ℂ) :=
    (pairWeight r s:ℂ) * (conj u * v * phase (frequency s.val - frequency r.val) x)
  have l (r : Fin d) (u : ℂ) :
      ∑ s, f r s u (pair i j a b s) = f r i u a + f r j u b :=
    pair_sum h a b (fun s v => f r s u v) (by simp [f])
  change ∑ r, ∑ s, f r s (pair i j a b r) (pair i j a b s) = _
  simp_rw [l]
  rw [pair_sum h a b (fun r v => f r i v a + f r j v b) (by simp [f])]
  unfold f
  rw [weight_real,weight_real,swapped i j a b,Complex.re_eq_add_conj,pairWeight,pairWeight]
  push_cast
  ring

theorem interference (h : i ≠ j) (z : ℝ) (a b : ℂ) (x : ℝ) :
    stress z (pair i j a b) x = z + (frequency i.val * ‖a‖^2 + frequency j.val * ‖b‖^2 +
      (frequency i.val + frequency j.val) *
        (conj a * b * phase (frequency j.val - frequency i.val) x).re) := by
  rw [stress_eq,pair_current h,← Complex.ofReal_add,← Complex.ofReal_mul,
    ← Complex.ofReal_add,Complex.ofReal_re]

end
end Theory.ThermalCircle.Wave
