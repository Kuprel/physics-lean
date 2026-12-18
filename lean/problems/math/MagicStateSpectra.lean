import math.SpectrumObstruction

/-!
# Five proposed distributions cannot occur

The numbers are the even-weight coefficients in Appendix B of Kalra
and Prakash, <https://arxiv.org/abs/2501.10163v3>. The names correspond to
the equation numbers. `Realizable` quantifies over the quaternary code
itself. These exclusions leave other distributions at the same lengths open.
-/

namespace Theory.HermitianCode.Candidates

def Realizable (m : ℕ) (A : List ℕ) : Prop :=
  ∃ C : Code (Fin (2*m+1)), Isotropic C ∧ Module.finrank Letter C = m ∧ HasSpectrum C A

theorem norm_of_code {m : ℕ} {A : List ℕ} (h : Realizable m A) :
    Represented (candidateNorm m A) := by
  obtain ⟨C,hC,d,a⟩ := h
  exact necessary_norm hC (Fintype.card_fin _) d a

def b2 : List ℕ :=
  [1,0,0,90,1314,348,107280,434880,1282869,1543428,738072,86022]

def b3 : List ℕ :=
  [1,0,0,810,8985,13134,19728,362820,6283203,24574140,64556616,91398066,
    63125091,16705494,1387368]

def b6 : List ℕ :=
  [1,0,39,1155,8679,8796,112482,487338,2805963,5398860,5548959,2268459,136485]

def b8 : List ℕ :=
  [1,0,522,15045,163953,889332,2605962,3622425,3506211,24209232,130869318,
    302765415,355566699,209428092,39798054,301563]

def b10 : List ℕ :=
  [1,0,573,4548,10872,57435,1568526,2104353,14274369,4369902,141384465,
    311881446,382394646,166952583,30493908,18244197]

theorem exclude_b2 : ¬Realizable 11 b2 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 11 b2 = 4^8 * 486 by decide +kernel] at q
  exact dyadic_obstruction (by decide) (by decide) q

theorem exclude_b3 : ¬Realizable 14 b3 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 14 b3 = 4^12 * 162 by decide +kernel] at q
  exact dyadic_obstruction (by decide) (by decide) q

theorem exclude_b6 : ¬Realizable 12 b6 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 12 b6 = 106168320 by decide +kernel] at q
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact inert_obstruction (p:=5) (by decide +kernel) (by decide) (by decide) q

theorem exclude_b8 : ¬Realizable 15 b8 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 15 b8 = 4^11 * 486 by decide +kernel] at q
  exact dyadic_obstruction (by decide) (by decide) q

theorem exclude_b10 : ¬Realizable 15 b10 := by
  intro h
  have q := norm_of_code h
  rw [show candidateNorm 15 b10 = 60133736448 by decide +kernel] at q
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  exact inert_obstruction (p:=59) (by decide +kernel) (by decide) (by decide) q

theorem five_exclusions :
    ¬Realizable 11 b2 ∧ ¬Realizable 14 b3 ∧ ¬Realizable 12 b6 ∧
    ¬Realizable 15 b8 ∧ ¬Realizable 15 b10 :=
  ⟨exclude_b2,exclude_b3,exclude_b6,exclude_b8,exclude_b10⟩

end Theory.HermitianCode.Candidates
