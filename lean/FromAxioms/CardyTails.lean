import FromAxioms.ModularSpectrum
import FromAxioms.WindowCount

/-!
# Suppression outside the two chiral energy windows

The saddle in each sector has bE = X = π²c/(6b). Tilt the inverse
temperatures by factors 1−l and 1−r. Four choices control the two
ends of each window. Their combined contribution is at most half
the vacuum lower bound on the full partition function.
-/

namespace FromAxioms.CardyTails
noncomputable section
open ModularSpectrum WindowCount Real

variable {ι : Type*} {c E F t : ℝ}

structure Saddle (c E : ℝ) where
  b : ℝ
  X : ℝ
  pos : 0 < b
  xpos : 0 < X
  hot : b ≤ 2*π^2
  center : b*E = X
  dual : scale c / b = X

namespace Saddle

variable (A : Saddle c E)

def offset (e : ℝ) := A.b * (e - E)

theorem shift {l : ℝ} (hl : |l| ≤ 1/2) :
    0 < (1-l)*A.b ∧ (1-l)*A.b ≤ 4*π^2 ∧
    scale c / ((1-l)*A.b) ≤ A.X + l*A.X + 2*l^2*A.X := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hl
  have h : 0 < 1-l := by linarith
  refine ⟨mul_pos h A.pos,?_,?_⟩
  · nlinarith [A.pos,A.hot]
  rw [mul_comm (1-l),div_mul_eq_div_div, A.dual,div_le_iff₀ h]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg l) A.xpos.le)
    (show 0 ≤ 1-2*l by linarith)]

end Saddle

variable (S : Spectrum ι c) (A : Saddle c E) (B : Saddle c F)

def budget (l r : ℝ) :=
  S.cost + log 8 + 2*l^2*A.X + 2*r^2*B.X

theorem tilt (l r : ℝ) (hl : |l| ≤ 1/2) (hr : |r| ≤ 1/2) :
    Tail (weight S.p S.q A.b B.b)
      (fun i => budget S A B l r ≤ l*A.offset (S.p i) + r*B.offset (S.q i))
      (exp (A.X+B.X) / 8) := by
  obtain ⟨u,hu,eu⟩ := A.shift hl
  obtain ⟨v,hv,ev⟩ := B.shift hr
  let k := -l*A.X - r*B.X - budget S A B l r
  have hf := S.finite _ _ u v
  refine ⟨_,hf.mul_left (exp k),fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le,?_,?_⟩
  · rw [hf.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (S.hot u v hu hv).2 (exp_pos _).le).trans ?_
    rw [← exp_add,← show exp (log 8) = 8 from exp_log (by norm_num),← exp_sub,exp_le_exp]
    unfold k budget
    linarith
  intro i hi
  simp only [weight,← exp_add,exp_le_exp]
  rw [Saddle.offset,Saddle.offset,mul_sub A.b,mul_sub B.b,A.center,B.center] at hi
  unfold k
  linarith

def window (t E F : ℝ) :=
  {i | |S.p i - E| ≤ 4*t*E ∧ |S.q i - F| ≤ 4*t*F}

theorem outside (ht : 0 < t) (ht' : t ≤ 1/4)
    (hA : S.cost + log 8 ≤ 2*t^2*A.X) (hB : S.cost + log 8 ≤ 2*t^2*B.X) :
    Tail (weight S.p S.q A.b B.b) (fun i => i ∉ window S t E F)
      (exp (A.X+B.X) / 2) := by
  have h : |t| ≤ 1/2 := by rw [abs_of_pos ht];linarith
  have hn : |-t| ≤ 1/2 := by rwa [abs_neg]
  have hz : |(0:ℝ)| ≤ 1/2 := by norm_num
  have H := ((tilt S A B t 0 h hz).union (tilt S A B (-t) 0 hn hz)).union
    ((tilt S A B 0 t hz h).union (tilt S A B 0 (-t) hz hn))
  obtain ⟨g,hg,ng,bg,eg⟩ := H
  refine ⟨g,hg,ng,bg.trans_eq (by ring),?_⟩
  intro i hi
  apply eg
  simp only [window, Set.mem_ofPred_eq,abs_le] at hi
  simp only [budget,Saddle.offset,neg_sq,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,
    zero_add,add_zero]
  by_cases hp : -(4*t*E) ≤ S.p i - E ∧ S.p i - E ≤ 4*t*E
  · right
    rcases not_and_or.mp (fun e => hi ⟨hp,e⟩) with hq|hq
    · right
      have e := mul_le_mul_of_nonneg_left (le_of_not_ge hq) (mul_pos ht B.pos).le
      rw [← B.center] at hB ⊢
      linarith
    · left
      have e := mul_le_mul_of_nonneg_left (le_of_not_ge hq) (mul_pos ht B.pos).le
      rw [← B.center] at hB ⊢
      linarith
  · left
    rcases not_and_or.mp hp with hq|hq
    · right
      have e := mul_le_mul_of_nonneg_left (le_of_not_ge hq) (mul_pos ht A.pos).le
      rw [← A.center] at hA ⊢
      linarith
    · left
      have e := mul_le_mul_of_nonneg_left (le_of_not_ge hq) (mul_pos ht A.pos).le
      rw [← A.center] at hA ⊢
      linarith

end
end FromAxioms.CardyTails
