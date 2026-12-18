import math.MaxwellOptics

/-!
# Maxwell characteristics from the principal equations for the field itself
-/
namespace Theory.FieldOptics
noncomputable section
open Matrix Curvature Maxwell OpticalPhase MaxwellOptics
variable {A : Type*} [CommRing A] {n : ℕ} (q : Matrix (Fin n) (Fin n) A)

abbrev Form (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin n) A

def wedge (k a : Fin n → A) := outer k a - outer a k
def exteriorSymbol (k : Fin n → A) (F : Form n A) (i j l : Fin n) :=
  k i * F j l + k j * F l i + k l * F i j
def contract (k : Fin n → A) (F : Form n A) (d : Fin n) :=
  pair q k (fun i => F i d)

def RegularWave (F : Form n A) := ∀ z : A, (∀ i j, z * F i j = 0) → z = 0

structure Principal (k : Fin n → A) (F : Form n A) : Prop where
  skew : Fᵀ = -F
  bianchi : ∀ i j l, exteriorSymbol k F i j l = 0
  source : ∀ d, contract q k F d = 0

variable {k a b : Fin n → A} {F : Form n A} {r : Fin n}

theorem wedge_apply (k a : Fin n → A) (i j) :
    wedge k a i j = k i * a j - a i * k j := rfl

theorem wedge_skew (k a : Fin n → A) : (wedge k a)ᵀ = -wedge k a := by
  ext i j
  rw [transpose_apply,Matrix.neg_apply,wedge_apply,wedge_apply]
  ring

theorem gauge_wedge (k a : Fin n → A) (z : A) : wedge k (a + z • k) = wedge k a := by
  ext i j
  simp only [wedge_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- On any patch where one phase derivative is invertible, the
Bianchi symbol forces the leading alternating field to be decomposable. -/
theorem factor (hr : IsUnit (k r)) (sk : Fᵀ = -F)
    (h : ∀ i j l, exteriorSymbol k F i j l = 0) :
    ∃ a, F = wedge k a := by
  obtain ⟨v,hv⟩ := hr.exists_left_inv
  refine ⟨fun j => v * F r j,?_⟩
  ext i j
  have e := h r i j
  rw [exteriorSymbol,show F j r = -F r j from
    congrArg (fun M : Form n A => M r j) sk] at e
  rw [wedge_apply]
  linear_combination v * e - F i j * hv

theorem gauge_iff (hr : IsUnit (k r)) :
    wedge k a = wedge k b ↔ ∃ z : A, b = a + z • k := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := hr.exists_left_inv
    refine ⟨v * (b r - a r),funext fun j => ?_⟩
    have e := congrArg (fun M : Form n A => M r j) h
    change k r * a j - a r * k j = k r * b j - b r * k j at e
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -v * e + (a j - b j) * hv
  rintro ⟨z,rfl⟩
  exact (gauge_wedge k a z).symm

theorem contract_wedge (k a : Fin n → A) d :
    contract q k (wedge k a) d = pair q k k * a d - pair q k a * k d := by
  simp only [contract,wedge_apply,pair,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]

theorem characteristic (h : Principal q k F) (hf : RegularWave F)
    (he : F = wedge k a) : pair q k k = 0 := by
  apply hf
  intro i j
  have e (s) := h.source s
  rw [he,wedge_apply]
  simp only [he,contract_wedge] at e
  linear_combination k i * e j - k j * e i

theorem transverse (h : Principal q k F) (hf : RegularWave F)
    (hr : IsUnit (k r)) (he : F = wedge k a) : pair q k a = 0 := by
  have e := h.source r
  rw [he,contract_wedge,characteristic q h hf he,zero_mul,zero_sub,neg_eq_zero] at e
  exact hr.mul_left_eq_zero.mp e

end
end Theory.FieldOptics
