import math.GordonCurrent

/-!
# Feynman-gauge numerator of the one-loop vertex

Use the time-positive product of GordonCurrent. Contract the two photon
indices before reducing between external spinors.
-/
namespace Theory.FormFactor.Loop
noncomputable section
open QEDScattering Matrix

def basis (i : Fin 4) : Four := Pi.single i 1
def sign (i : Fin 4) : ℂ := if i = 0 then 1 else -1

def close (M : SpinMatrix) : SpinMatrix :=
  ∑ i, sign i • (G (basis i) * M * G (basis i))

theorem resolve (a : Four) :
    (∑ i, (sign i * g (basis i) a) • G (basis i)) = G a := by
  have he (i : Fin 4) : sign i * g (basis i) a = a i := by
    fin_cases i <;> simp [sign,g,basis,QED.dot_expand]
  simp only [he]
  simp only [G,basis,QED.slash_single]
  rw [Soft.slash, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QED.real_smul_matrix,smul_comm]

theorem close_one : close 1 = (4:ℂ) • (1 : SpinMatrix) := by
  simp only [close,mul_one,square,smul_smul]
  have h (i : Fin 4) : sign i * g (basis i) (basis i) = 1 := by
    fin_cases i <;> simp [sign,g,basis,QED.dot_expand]
  simp only [h,one_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_cast

theorem move (a : Four) (M : SpinMatrix) :
    close (G a * M) = (2:ℂ) • (M * G a) - G a * close M := by
  have h (i : Fin 4) :
      sign i • (G (basis i) * (G a * M) * G (basis i)) =
        (2:ℂ) • (M * ((sign i * g (basis i) a) • G (basis i))) -
        G a * (sign i • (G (basis i) * M * G (basis i))) := by
    rw [← mul_assoc (G (basis i)),shift (basis i) a]
    simp only [sub_mul,smul_mul_assoc,one_mul,mul_smul_comm,mul_assoc]
    module
  unfold close
  simp only [h,Finset.sum_sub_distrib,← Finset.smul_sum,← Finset.mul_sum,resolve]

theorem close_G (a : Four) : close (G a) = (-2:ℂ) • G a := by
  have h := move a 1
  rw [mul_one,one_mul,close_one,mul_smul_comm,mul_one] at h
  rw [h]
  module

theorem close_two (a b : Four) : close (G a * G b) = (4*g a b) • (1 : SpinMatrix) := by
  rw [move,close_G,mul_smul_comm,shift a b]
  module

theorem close_three (a b c : Four) :
    close (G a * G b * G c) = (-2:ℂ) • (G c * G b * G a) := by
  rw [mul_assoc,move,close_two,mul_smul_comm,mul_one,shift b c,sub_mul,smul_mul_assoc,one_mul]
  module

def line (m : ℝ) (a : Four) := G a + (m:ℂ) • (1 : SpinMatrix)

def numerator (m : ℝ) (A a B : Four) := close (line m A * G a * line m B)

theorem close_add (M N : SpinMatrix) : close (M+N) = close M + close N := by
  simp only [close,mul_add,add_mul,smul_add,Finset.sum_add_distrib]

theorem close_scale (z : ℂ) (M : SpinMatrix) : close (z • M) = z • close M := by
  simp only [close,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem contraction (m : ℝ) (A a B : Four) :
    numerator m A a B = (-2:ℂ) • (G B * G a * G A) +
      (4*m*(g A a + g a B)) • (1 : SpinMatrix) - (2*(m:ℂ)^2) • G a := by
  simp only [numerator,line,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    close_add,close_scale,close_three,close_two,close_G]
  module

/-- The quadratic centered term has only Dirac structure after the
symmetric tensor replacement rᵢrⱼ ↦ gᵢⱼ r²/4. -/
theorem trace_part (s : ℂ) (a : Four) :
    (s/4) • close (close (G a)) = s • G a := by
  rw [close_G,close_scale,close_G]
  module

/-- Pairing opposite loop momenta removes both linear terms. -/
theorem even (m : ℝ) (A a B r : Four) :
    numerator m (A-r) a (B-r) + numerator m (A+r) a (B+r) =
      (2:ℂ) • (numerator m A a B + close (G r * G a * G r)) := by
  have plus (v w : Four) : G (v+w) = G v + G w := by rw [G,G,G,QED.slash_add,smul_add]
  have h (v : Four) : line m (v-r) = line m v - G r := by
    rw [line,line,G_sub]; abel
  have t (v : Four) : line m (v+r) = line m v + G r := by
    rw [line,line,plus]; abel
  rw [numerator,numerator,numerator,h,h,t,t,← close_add,← close_add,← close_scale]
  congr 1
  rw [two_smul]
  noncomm_ring

end
end Theory.FormFactor.Loop
