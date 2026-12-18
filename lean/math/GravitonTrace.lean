import math.VertexContraction
import math.EuclideanGamma

/-!
# Chiral trace on the two-loop, all-plus gravity cut

The null four-vectors are a = ℓ₁, b = k₃ and c = k₄. The other
cut momentum is ℓ₂ = a + b + c. We use the time-positive Clifford
matrices of GordonCurrent.
-/
namespace Theory.GravitonTrace
noncomputable section
open QEDScattering Matrix FormFactor FormFactor.Loop
open QEDLoop (parity)

theorem flip (i : Fin 4) : G (basis i) * parity = -(parity * G (basis i)) := by
  rw [G,basis,QED.slash_single,smul_mul_assoc,mul_smul_comm,← smul_neg]
  congr 1
  fin_cases i <;> ext p q <;> fin_cases p <;> fin_cases q <;>
    simp [parity,Soft.gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3]

theorem close_parity : close parity = (-4:ℂ) • parity := by
  have e : close parity = -parity * close 1 := by
    simp only [close,mul_one,Finset.mul_sum,mul_smul_comm,flip,mul_assoc,neg_mul]
  rw [e,close_one,mul_smul_comm,mul_one,neg_smul,smul_neg]

theorem dual (A B : SpinMatrix) : trace (A * close B) = trace (close A * B) := by
  simp only [close,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    trace_sum,trace_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc A,trace_mul_comm _ (G (basis i))]
  simp only [mul_assoc]

theorem projected (p q : Four) :
    trace ((1-parity) * (G p * G q)) / 2 = 2*g p q := by
  have ht : trace parity = 0 := by
    rw [trace,Fin.sum_univ_four]
    change (1:ℂ)+1+(-1)+(-1) = 0
    norm_num
  have h := dual parity (G p * G q)
  rw [close_parity,close_two,mul_smul_comm,mul_one,trace_smul,ht,smul_zero,
    smul_mul_assoc,trace_smul,smul_eq_mul] at h
  have t := congrArg trace (clifford p q)
  rw [trace_add,trace_mul_comm (G q),trace_smul,smul_eq_mul,trace_one,Fintype.card_fin] at t
  rw [sub_mul,one_mul,trace_sub]
  linear_combination t / 4 - h / 8

theorem null_cycle {p : Four} (hp : g p p = 0) (q : Four) :
    G p * G q * G p = (2*g p q) • G p := by
  rw [shift,sub_mul,smul_mul_assoc,one_mul,mul_assoc,square,hp,zero_smul,mul_zero,sub_zero]

theorem leg {a b c : Four} (ha : g a a = 0) (hb : g b b = 0) (hc : g c c = 0) :
    G a * G (a+b+c) * G b * G c = (2*g c b) • (G a * G c) := by
  have e (p q : Four) : G (p+q) = G p + G q := by rw [G,G,G,QED.slash_add,smul_add]
  rw [e,e,mul_add,mul_add,square,ha,zero_smul,zero_add,add_mul,mul_assoc,
    square,hb,zero_smul,mul_zero,zero_add,mul_assoc,mul_assoc,← mul_assoc (G c),null_cycle hc,mul_smul_comm]

theorem reverse_leg {a b c : Four} (ha : g a a = 0) (hb : g b b = 0) (hc : g c c = 0) :
    G a * G (a+b+c) * G c * G b = (2*g b c) • (G a * G b) := by
  rw [add_right_comm a b c,leg ha hc hb]

def product (a b c : Four) :=
  (G a * G (a+b+c) * G b * G c) * (G a * G (a+b+c) * G c * G b)

theorem numerator {a b c : Four} (ha : g a a = 0) (hb : g b b = 0) (hc : g c c = 0) :
    trace ((1-parity) * product a b c) / 2 =
      (2*g a b) * (2*g a c) * (2*g b c)^2 := by
  have h : g c b = g b c := by simp only [g,QED.dot_expand]; congr 2; ring
  rw [product,leg ha hb hc,reverse_leg ha hb hc,h,smul_mul_smul_comm,
    ← mul_assoc (G a * G c),null_cycle ha,smul_mul_assoc,smul_smul,
    mul_smul_comm,trace_smul,smul_eq_mul,mul_div_assoc,projected]
  ring

end
end Theory.GravitonTrace
