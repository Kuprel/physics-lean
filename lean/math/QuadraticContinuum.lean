import math.QuadraticFrozen
import math.QuadraticCyclic

/-!
# Vacuum cyclicity for the continuum observables

Use just the rotations of integrated fields. Constant distributions
already suffice to recover each pair creation by differentiation.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies CyclicIsometry CyclicDictionary HamiltonianDictionary
open MeasureTheory WordWeights WordOperators
open scoped InnerProductSpace ComplexConjugate

variable {H I K E Y : Type} [MetricSpace Y] [NormedAddCommGroup H]
  {x : I → H}

def Density.constantPair (x : I → H) (Y : Type) [MetricSpace Y]
    (z : Fin 2 → I) (a : ℂ) : Density x Y where
  legs _ _ := z
  amplitude _ _ := a
  continuous_legs _ := continuous_const
  continuous_amplitude := continuous_const
  bounded := ⟨_,mul_nonneg (by positivity) (cost_nonneg x z),fun _ _ => le_rfl⟩

abbrev FieldTest (x : I → H) (Y : Type) [MetricSpace Y] := Density x Y × ℝ × ℝ

def inverseTest (q : FieldTest x Y) : FieldTest x Y := (q.1,q.2.1,-q.2.2)

variable [InnerProductSpace ℂ H] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {t : ℂ} {f : Prep I → K} {g : Prep I → E}
  (m : Model t x f) (n : Model t x g) (μ : Measure Y) [IsProbabilityMeasure μ]

def Model.observeField (q : FieldTest x Y) : K → K :=
  (m.continuumFlow q.1 q.2.1 μ).U q.2.2

theorem Model.pairedField : Paired (m.observeField μ) inverseTest :=
  fun q => HamiltonianDictionary.paired (m.continuumFlow q.1 q.2.1 μ) q.2.2

theorem Model.transportField {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p) (q : FieldTest x Y)
    (w : K) : T (m.observeField μ q w) = n.observeField μ q (T w) :=
  m.distributed_transport n (q.1.freeze q.2.1) μ e 0 q.2.2 w

theorem Model.constant_derivative (z : Fin 2 → I) (a : ℂ) (p : Prep I) :
    HasDerivAt (fun r => m.observeField μ (Density.constantPair x Y z a,0,r) (f p))
      (-Complex.I • (a • create z f p + conj a • annihilate t x z f p)) 0 := by
  let F := Density.constantPair x Y z a
  have e : m.integrated F μ 0 (input f p) = Complex.I •
      (a • create z f p + conj a • annihilate t x z f p) := by
    simp only [Model.integrated,m.point_word,F,Density.constantPair]
    simp
  have u := (m.fixed_law F 0 μ).derivative (input f p) 0
  rw [Stone.Flow.zero,e,← neg_smul] at u
  exact u

def Model.missesField (y : K) := ∀ w, ⟪word (m.observeField μ) (f vac) w,y⟫_ℂ = 0

theorem Model.cyclicField : Total (word (m.observeField μ) (f vac)) := by
  intro y h
  change m.missesField μ y at h
  apply m.total
  rintro ⟨k,p⟩
  induction k generalizing y with
  | zero =>
    have a : p = vac.2 := funext fun i => i.1.elim0
    rw [a]
    exact h []
  | succ k ih =>
    rw [← build (f := f) p]
    let z (i : Fin 2) := p (0,i)
    let q : Prep I := ⟨k,p ∘ PairRemoval.up⟩
    apply separate (v := annihilate t x z f q)
    intro a
    let j (r : ℝ) : FieldTest x Y := (Density.constantPair x Y z a,0,r)
    have w : (fun r => ⟪m.observeField μ (j r) (f q),y⟫_ℂ) = fun _ => 0 := by
      funext r
      rw [m.pairedField]
      refine ih _ ?_ q.2
      intro u
      rw [← m.pairedField]
      exact h (j r :: u)
    have d := (m.constant_derivative μ z a q).inner ℂ (hasDerivAt_const (0:ℝ) y)
    simp only [inner_zero_right,zero_add] at d
    exact d.unique (w.symm ▸ hasDerivAt_const (0:ℝ) (0:ℂ))

end
end Theory.QuadraticWords
