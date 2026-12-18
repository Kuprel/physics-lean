import math.MatterVertices

/-!
# Minimal dimension for lepton number violation

Count local polynomial operators made of the five left-handed Weyl
multiplets, conjugates, one scalar doublet and neutral insertions.
It suffices to impose two necessary conditions on a nonzero component.
These are the spin central element and the hypercharge circle. At
dimension at most five they also fix the violating field content.
-/
namespace Theory.Weinberg
open MatterVertices MatterVertices.Weyl Charges
noncomputable section

/-- True in the second slot denotes a conjugate. -/
abbrev Leg := Weyl × Bool

def sign (c : Bool) : ℤ := if c then -1 else 1

def hyper (f : Leg) : ℤ := sign f.2 * match f.1 with
  | Q => 1
  | U => -4
  | D => 2
  | L => -3
  | E => 6

def lepton (f : Leg) : ℤ := sign f.2 * match f.1 with
  | L => 1
  | E => -1
  | _ => 0

theorem normalization {q e : ℝ} (h : Consistent (family q e)) (f : Leg) :
    (hyper f : ℝ) = (sign f.2 : ℝ) * 6 * y q e f.1 := by
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp h
  rcases f with ⟨i,b⟩
  cases i <;> cases b <;> norm_num [hyper,sign,y,HiggsTerms.left,HiggsTerms.right,
    down,neutrino]

def doublet (c : Bool) : Leg := (L,c)

private theorem two (f g : Leg) (hl : lepton f + lepton g ≠ 0) :
    hyper f + hyper g ≠ 0 ∧ hyper f + hyper g ≠ -3 ∧ hyper f + hyper g ≠ 3 ∧
    (hyper f + hyper g = -6 → f = doublet false ∧ g = doublet false) ∧
    (hyper f + hyper g = 6 → f = doublet true ∧ g = doublet true) := by
  revert hl
  rcases f with ⟨i,b⟩
  rcases g with ⟨j,c⟩
  cases i <;> cases j <;> cases b <;> cases c <;> decide

/-- d counts all remaining mass dimension, for instance a derivative
counts one and a field strength or a curvature counts two. -/
structure Content where
  spinors : List Leg
  direct : ℕ
  dual : ℕ
  d : ℕ

def operator (c : Bool) : Content :=
  ⟨[doublet c,doublet c],if c then 0 else 2,if c then 2 else 0,0⟩

namespace Content

def dim₂ (a : Content) := 3*a.spinors.length + 2*(a.direct+a.dual+a.d)
def number (a : Content) := (a.spinors.map lepton).sum
def charge (a : Content) :=
  (a.spinors.map hyper).sum + 3*((a.direct:ℤ) - (a.dual:ℤ))

def allowed (a : Content) : Prop :=
  ∃ w : ℂ, w ≠ 0 ∧ (-1:ℂ)^a.spinors.length * w = w ∧
    ∀ t : ℝ, Complex.exp (((a.charge:ℝ)/6*t : ℝ)*Complex.I) * w = w

theorem tests {a : Content} (h : a.allowed) :
    Even a.spinors.length ∧ a.charge = 0 := by
  obtain ⟨w,hw,hs,hy⟩ := h
  refine ⟨(neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp
    ((mul_eq_right₀ hw).mp hs),?_⟩
  have e : (a.charge:ℝ)/12 = 0 := by
    apply ChargeTests.phase_fixed hw
    intro t
    rw [show 2*((a.charge:ℝ)/12)*t = (a.charge:ℝ)/6*t by ring]
    exact hy t
  exact_mod_cast (by linarith : (a.charge:ℝ) = 0)

theorem classify {a : Content} (h : a.allowed) (l : a.number ≠ 0) (hd : a.dim₂ ≤ 10) :
    a = operator false ∨ a = operator true := by
  obtain ⟨⟨k,hk⟩,hy⟩ := tests h
  rcases a with ⟨s,p,m,d⟩
  simp only [dim₂,number,charge] at l hd hy hk
  have hp : s.length ≠ 0 := by
    intro hn
    simp [List.length_eq_zero_iff.mp hn] at l
  have hs : s.length = 2 := by omega
  obtain ⟨f,g,rfl⟩ := List.length_eq_two.mp hs
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.length_cons,
    List.length_nil] at l hd hy
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := two f g l
  have he : (hyper f + hyper g = -6 ∧ p = 2 ∧ m = 0 ∧ d = 0) ∨
      (hyper f + hyper g = 6 ∧ p = 0 ∧ m = 2 ∧ d = 0) := by omega
  rcases he with ⟨e,rfl,rfl,rfl⟩ | ⟨e,rfl,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := h₃ e
    exact Or.inl rfl
  · obtain ⟨rfl,rfl⟩ := h₄ e
    exact Or.inr rfl

theorem lower_bound {a : Content} (h : a.allowed) (l : a.number ≠ 0) :
    2*5 ≤ a.dim₂ := by
  by_cases hd : a.dim₂ ≤ 10
  · rcases classify h l hd with rfl | rfl <;> decide
  · omega

theorem sharp : (operator false).dim₂ = 2*5 ∧ (operator false).number = 2 ∧
    (operator false).charge = 0 ∧ (operator false).allowed := by
  refine ⟨by decide,by decide,by decide,1,one_ne_zero,?_,?_⟩
  · change (-1:ℂ)^2 * 1 = 1
    norm_num
  · intro t
    rw [show (operator false).charge = 0 by decide]
    simp

end Content
end
end Theory.Weinberg
