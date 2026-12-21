import math.BilocalDrive

/-!
# The squeezing ladder for a packet of arbitrary nonzero norm

Choose q so that q times the squared norm of the packet is one.
The pair generators are scaled by q and level k by q^k. This only
rescales the operators, without adding normalized packet labels.
-/
namespace Theory.BilocalSource
noncomputable section
set_option autoImplicit false
open SingletFamilies PairRemoval WordOperators Squeezing
open scoped InnerProductSpace ComplexConjugate

variable {D : ℕ} {I H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {x : I → H} {f : Prep I → K} {i : I}

def gain (D : ℕ) (q : ℝ) : ℂ := strength D * q

theorem gain_real (D : ℕ) (q : ℝ) : conj (gain D q) = gain D q := by
  simp [gain,strength]

def raising (D : ℕ) (q : ℝ) (i : I) (f : Prep I → K) :=
  closedPairs f (fun p => gain D q • create (twice i) f p)

def lowering (D : ℕ) (q : ℝ) (x : I → H) (i : I) (f : Prep I → K) :=
  closedPairs f (fun p => gain D q • annihilate (D:ℂ)⁻¹ x (twice i) f p)

def scaled (D : ℕ) (q : ℝ) (i : I) (f : Prep I → K) (k : ℕ) :=
  (coeff D k * (q:ℂ)^k) • f (tower i k)

theorem scaled_zero (D : ℕ) (q : ℝ) (i : I) (f : Prep I → K) :
    scaled D q i f 0 = f vac := by
  simpa only [scaled,level,pow_zero,mul_one] using zero D i f

theorem scaled_dual (v : Realizes (D:ℂ)⁻¹ x f) (q : ℝ) (i : I) :
    Adjoints (raising D q i f) (lowering D q x i f) := by
  have e : tested f (fun p => gain D q • create (twice i) f p)
      (fun p => gain D q • annihilate (D:ℂ)⁻¹ x (twice i) f p) := by
    intro p r
    rw [inner_smul_left,inner_smul_right,test _ v,gain_real]
  exact ⟨(pairs f _).isClosed_topologicalClosure,(pairs f _).isClosed_topologicalClosure,
    fun h k => close_both e h k⟩

theorem scaled_ladder (v : Realizes (D:ℂ)⁻¹ x f) (d : 0 < D) {q : ℝ}
    (e : (q:ℂ) * ⟪x i,x i⟫_ℂ = 1) :
    Ladder (raising D q i f) (lowering D q x i f) D (scaled D q i f) := by
  refine ⟨scaled_dual v q i,?_,?_,?_,?_⟩
  · simpa [scaled,coeff] using unit v i
  · have p : (f (tower i 0),gain D q • annihilate (D:ℂ)⁻¹ x (twice i) f (tower i 0)) ∈
        lowering D q x i f := labelled f _ _
    simpa [scaled,coeff,annihilate,tower] using p
  · intro k
    have p : (f (tower i k),gain D q • create (twice i) f (tower i k)) ∈
        raising D q i f := labelled f _ _
    have b := (raising D q i f).smul_mem (coeff D k * (q:ℂ)^k) p
    change (scaled D q i f k,(coeff D k * (q:ℂ)^k) • gain D q •
      create (twice i) f (tower i k)) ∈ _ at b
    rw [rise,smul_smul,show coeff D k * (q:ℂ)^k * gain D q =
      (2*(k+1:ℂ)) * (coeff D (k+1) * (q:ℂ)^(k+1)) by
        rw [gain,pow_succ]
        linear_combination (q:ℂ)^k * q * ascend D k,mul_smul] at b
    exact b
  intro k
  have p : (f (tower i (k+1)),gain D q • annihilate (D:ℂ)⁻¹ x (twice i) f (tower i (k+1))) ∈
      lowering D q x i f := labelled f _ _
  have b := (lowering D q x i f).smul_mem (coeff D (k+1) * (q:ℂ)^(k+1)) p
  change (scaled D q i f (k+1),(coeff D (k+1) * (q:ℂ)^(k+1)) • gain D q •
    annihilate (D:ℂ)⁻¹ x (twice i) f (tower i (k+1))) ∈ _ at b
  have a : coeff D (k+1) * (q:ℂ)^(k+1) * (gain D q *
      (rate (D:ℂ)⁻¹ (k+1) * ⟪x i,x i⟫_ℂ^2)) =
      ((D:ℂ)+2*k) * (coeff D k * (q:ℂ)^k) := by
    calc
      _ = (coeff D (k+1) * (strength D * (rate (D:ℂ)⁻¹ (k+1) * 1^2))) *
          ((q:ℂ) * ⟪x i,x i⟫_ℂ)^2 * (q:ℂ)^k := by rw [gain,pow_succ]; ring
      _ = _ := by rw [e,descend d]; ring
  rw [fall,smul_smul (gain D q),smul_smul,a,mul_smul] at b
  exact b

end
end Theory.BilocalSource
