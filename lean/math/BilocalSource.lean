import math.WordClosure
import math.BilocalTower

/-!
# From normalized bilocals to the quadratic source

A drive coupling to the sum of the constituent squares has strength
√(2D) relative to the normalized pair. Both source graphs are the
closed spans of the actions on all words. The tower is one invariant
family inside this full domain.
-/
namespace Theory.BilocalSource
noncomputable section
set_option autoImplicit false
open SingletFamilies PairRemoval WordOperators CyclicIsometry
open scoped InnerProductSpace ComplexConjugate

variable {D : ℕ} {I H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {x : I → H} {f : Prep I → K}

def strength (D : ℕ) : ℂ := Real.sqrt (2*D)

theorem strength_sq (D : ℕ) : strength D ^ 2 = 2*D := by
  rw [strength,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

def coeff (D k : ℕ) := (strength D / 2)^k / (k.factorial:ℂ)

theorem ascend (D k : ℕ) :
    coeff D k * strength D = 2 * (k+1:ℂ) * coeff D (k+1) := by
  rw [coeff,coeff,pow_succ,Nat.factorial_succ]
  push_cast
  have h : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

theorem descend (d : 0 < D) (k : ℕ) :
    coeff D (k+1) * (strength D * (rate (D:ℂ)⁻¹ (k+1) * 1^2)) =
      (D + 2*(k:ℂ)) * coeff D k := by
  rw [rate_succ]
  have h : (D:ℂ) ≠ 0 := by exact_mod_cast d.ne'
  calc
    _ = (2*(k+1:ℂ)*coeff D (k+1))*strength D/2*(1+2*k*(D:ℂ)⁻¹) := by ring
    _ = _ := by
      rw [← ascend,mul_assoc,← sq,strength_sq]
      field_simp

def addMode (D : ℕ) (i : I) (f : Prep I → K) (p : Prep I) :=
  strength D • create (twice i) f p

def dropMode (D : ℕ) (x : I → H) (i : I) (f : Prep I → K) (p : Prep I) :=
  strength D • annihilate (D:ℂ)⁻¹ x (twice i) f p

def up (D : ℕ) (i : I) (f : Prep I → K) := closedPairs f (addMode D i f)

def down (D : ℕ) (x : I → H) (i : I) (f : Prep I → K) := closedPairs f (dropMode D x i f)

def level (D : ℕ) (i : I) (f : Prep I → K) (k : ℕ) := coeff D k • f (tower i k)

theorem zero (D : ℕ) (i : I) (f : Prep I → K) : level D i f 0 = f vac := by
  have e : tower i 0 = vac := by
    unfold tower vac
    congr 1
    exact funext fun j => j.1.elim0
  simp [level,coeff,e]

theorem empty (D : ℕ) (x : I → H) (i : I) (f : Prep I → K) :
    (level D i f 0,0) ∈ down D x i f := by
  have h : dropMode D x i f (tower i 0) = 0 := by
    simp [dropMode,tower,annihilate]
  have p := labelled f (dropMode D x i f) (tower i 0)
  rw [h] at p
  simpa only [down,level,coeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul] using p

theorem raise (D : ℕ) (i : I) (f : Prep I → K) (k : ℕ) :
    (level D i f k,(2*(k+1:ℂ)) • level D i f (k+1)) ∈ up D i f := by
  have h := (up D i f).smul_mem (coeff D k) (labelled f (addMode D i f) (tower i k))
  change (level D i f k,coeff D k • strength D • create (twice i) f (tower i k)) ∈ _ at h
  rw [rise,smul_smul,ascend,mul_smul] at h
  exact h

theorem lower (d : 0 < D) (i : I) (h : ⟪x i,x i⟫_ℂ = 1) (f : Prep I → K) (k : ℕ) :
    (level D i f (k+1),(D + 2*(k:ℂ)) • level D i f k) ∈ down D x i f := by
  have p := (down D x i f).smul_mem (coeff D (k+1))
    (labelled f (dropMode D x i f) (tower i (k+1)))
  change (level D i f (k+1),coeff D (k+1) • strength D •
    annihilate (D:ℂ)⁻¹ x (twice i) f (tower i (k+1))) ∈ _ at p
  rw [fall,h,smul_smul,smul_smul,← mul_assoc] at p
  change (level D i f (k+1), (D + 2*(k:ℂ)) • coeff D k • f (tower i k)) ∈ _
  rw [smul_smul,← descend d]
  simpa only [mul_assoc] using p

theorem pairing (s : Realizes (D:ℂ)⁻¹ x f) (i : I) :
    tested f (addMode D i f) (dropMode D x i f) := by
  intro p q
  rw [addMode,dropMode,inner_smul_left,inner_smul_right,test _ s,strength,Complex.conj_ofReal]

end
end Theory.BilocalSource
