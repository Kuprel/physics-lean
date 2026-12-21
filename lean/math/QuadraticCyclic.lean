import math.QuadraticRotations

/-!
# Cyclicity for the unitary exponentials alone

If a vector annihilates all vacuum words it also does so after
each inverse field rotation. Differentiating the two phase choices
1 and i recovers the creation part. This inductively tests every
preparation without any rank-one operators.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies CyclicIsometry CyclicDictionary HamiltonianDictionary
open SingletMinor (Slots)
open scoped InnerProductSpace ComplexConjugate

variable {H I K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {x : I → H} {t : ℂ} {f : Prep I → K} {k : ℕ}

abbrev Test (I : Type) := Smear I × ℝ

def reverse (j : Test I) : Test I := (j.1,-j.2)

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
theorem build (p : More k → I) :
    create (fun i => p (0,i)) f ⟨k,p ∘ up⟩ = f ⟨k+1,p⟩ := by
  have h : prepend (fun i => p (0,i)) (p ∘ up) = p := by
    funext ⟨i,j⟩
    cases i using Fin.cases <;> rfl
  rw [create,h]

theorem separate {w v y : K}
    (h : ∀ a : ℂ, ⟪-Complex.I • (a • w + conj a • v),y⟫_ℂ = 0) : ⟪w,y⟫_ℂ = 0 := by
  have p := h 1
  have q := h Complex.I
  simp only [inner_smul_left,inner_add_left,map_one,map_neg,Complex.conj_I,
    neg_neg,one_mul,mul_eq_zero,Complex.I_ne_zero,false_or] at p q
  apply mul_left_cancel₀ (show 2*Complex.I ≠ 0 by simp)
  linear_combination Complex.I * p - q

variable [CompleteSpace K] (m : Model t x f)

def Model.observe (j : Test I) : K → K := (m.rotation j.1).U j.2

theorem Model.paired : Paired m.observe reverse :=
  fun j => HamiltonianDictionary.paired (m.rotation j.1) j.2

def Model.misses (y : K) := ∀ w, ⟪word m.observe (f vac) w,y⟫_ℂ = 0

theorem Model.stable {y : K} (h : m.misses y) (j : Test I) :
    m.misses (m.observe (reverse j) y) := by
  intro w
  rw [← m.paired]
  exact h (j :: w)

theorem Model.probe {y : K} (p : Prep I)
    (b : ∀ v, m.misses v → ⟪f p,v⟫_ℂ = 0) (h : m.misses y) (z : Fin 2 → I) :
    ⟪create z f p,y⟫_ℂ = 0 := by
  apply separate (v := annihilate t x z f p)
  intro a
  let j := single z a
  have w : (fun r => ⟪(m.rotation j).U r (f p),y⟫_ℂ) = fun _ => 0 := by
    funext r
    exact (m.paired (j,r) _ _).trans (b _ (m.stable h (j,r)))
  have d := (m.differentiate z a p).inner ℂ (hasDerivAt_const (0:ℝ) y)
  simp only [inner_zero_right,zero_add] at d
  exact d.unique (w.symm ▸ hasDerivAt_const (0:ℝ) (0:ℂ))

theorem Model.tests (p : Prep I) (y : K) (h : m.misses y) : ⟪f p,y⟫_ℂ = 0 := by
  obtain ⟨n,p⟩ := p
  induction n generalizing y with
  | zero =>
    have a : p = vac.2 := funext fun i => i.1.elim0
    rw [a]
    exact h []
  | succ k ih =>
    rw [← build (f := f) p]
    exact m.probe ⟨k,p ∘ up⟩ (fun v hv => ih v hv (p ∘ up)) h _

theorem Model.cyclic : Total (word m.observe (f vac)) :=
  fun y h => m.total y fun p => m.tests p y h

theorem Model.regular (F : Stone.Flow K) :
    Regular (f vac) (action F) m.observe reverse := by
  refine ⟨?_,HamiltonianDictionary.paired F,m.paired,F.strong⟩
  intro y h
  apply m.cyclic
  intro w
  have e : word (act (action F) m.observe) (f vac) (w.map Sum.inr) =
      word m.observe (f vac) w := by
    induction w with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,word,ih]; rfl
  rw [← e]
  exact h _

end
end Theory.QuadraticWords
