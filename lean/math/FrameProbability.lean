import math.EffectProbability

/-!
# Finite complex frames determine the Born rule

The probability of an outcome depends only on its vector. A complete
measurement is any finite list of vectors whose outer products sum to
the identity. The vectors can be nonorthogonal and can have length
less than one. The same outcome may occur more than once.

No density, trace formula, regularity, or mixture law occurs in `Law`.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix Universal StateEffects StateAutomorphisms
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- The outer product can be completed to a resolution of the identity. -/
abbrev Outcome (ι : Type) [Fintype ι] [DecidableEq ι] :=
  {v : ι → ℂ // Effect (ketbra v v)}

def panel (v : Outcome ι) : M := ketbra v.val v.val

/-- All finite resolutions are allowed, including refinements and repetitions. -/
structure Law (p : Outcome ι → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  normalized : ∀ (κ : Type) [Fintype κ] (v : κ → Outcome ι),
    ∑ i, panel (v i) = 1 → ∑ i, p (v i) = 1

/-- Split an effect into the columns of its positive square root. -/
theorem resolve {E : M} (h : Effect E) :
    ∃ v : ι → Outcome ι, ∑ i, panel (v i) = E := by
  classical
  let D := CFC.sqrt E
  let a (i j : ι) := D j i
  have hd : D * Dᴴ = E := by
    have he : Dᴴ = D := (CFC.sqrt_nonneg E).posSemidef.isHermitian
    rw [he]
    exact CFC.sqrt_mul_sqrt_self E h.1.nonneg
  have sum : ∑ i, ketbra (a i) (a i) = E := by
    refine Eq.trans ?_ hd
    ext j k
    simp only [Matrix.sum_apply,ketbra_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,a]
  have each (i : ι) : Effect (ketbra (a i) (a i)) := by
    refine ⟨ketbra_posSemidef _,?_⟩
    have rest : E - ketbra (a i) (a i) =
        ∑ j ∈ Finset.univ.erase i, ketbra (a j) (a j) := by
      rw [← sum,Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    rw [show 1 - ketbra (a i) (a i) = (1-E) + (E - ketbra (a i) (a i)) by abel,rest]
    exact h.2.add (posSemidef_sum _ fun j _ => ketbra_posSemidef (a j))
  exact ⟨fun i => ⟨a i,each i⟩,sum⟩

def groupProbability (p : Outcome ι → ℝ) (E : M) : ℝ := by
  classical
  exact if he : Effect E then ∑ i, p ((resolve he).choose i) else 0

namespace Law
variable {p : Outcome ι → ℝ} (hp : Law p)
include hp

/-- Adjoin the same complementary list to either resolution. Normalization
forces equality of the two sums, including for zero outcomes. -/
theorem grouping {κ : Type} [Fintype κ] (v : κ → Outcome ι) {E : M}
    (he : Effect E) (hv : ∑ i, panel (v i) = E) :
    groupProbability p E = ∑ i, p (v i) := by
  classical
  obtain ⟨w,hw⟩ := resolve (E := 1-E) ⟨he.2,by rw [sub_sub_cancel]; exact he.1⟩
  have key {α : Type} [Fintype α] (u : α → Outcome ι)
      (hu : ∑ i, panel (u i) = E) : ∑ i, p (u i) + ∑ i, p (w i) = 1 := by
    have h := hp.normalized (α ⊕ ι) (Sum.elim u w) (by
      rw [Fintype.sum_sum_type]
      change ∑ i, panel (u i) + ∑ i, panel (w i) = 1
      rw [hu,hw,← add_sub_assoc,add_sub_cancel_left])
    rwa [Fintype.sum_sum_type] at h
  unfold groupProbability
  rw [dite_eq_left he]
  exact add_right_cancel ((key _ (resolve he).choose_spec).trans (key v hv).symm)

theorem single (v : Outcome ι) : groupProbability p (panel v) = p v := by
  simpa using hp.grouping (E := panel v) (fun _ : Unit => v) v.property (by simp)

theorem probability : Probability (groupProbability p) where
  total := by
    have h : Effect (1 : M) := ⟨.one,by rw [sub_self]; exact .zero⟩
    rw [hp.grouping _ h (resolve h).choose_spec]
    exact hp.normalized ι _ (resolve h).choose_spec
  nonneg E he := by
    rw [hp.grouping _ he (resolve he).choose_spec]
    exact Finset.sum_nonneg fun _ _ => hp.nonneg _
  add E F he hf hef := by
    obtain ⟨v,hv⟩ := resolve he
    obtain ⟨w,hw⟩ := resolve hf
    rw [hp.grouping (Sum.elim v w) hef (by
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) hv hw),hp.grouping v he hv,hp.grouping w hf hw,
      Fintype.sum_sum_type]
    rfl

end Law

/-- A linear table of numbers on the outcomes, without positivity or
normalization restrictions on the matrix argument. -/
def table (ι : Type) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →ₗ[ℝ] (Outcome ι → ℝ) where
  toFun X v := odds (panel v) X
  map_add' X Y := funext fun v => map_add (odds (panel v)) X Y
  map_smul' a X := funext fun v => map_smul (odds (panel v)) a X

theorem table_apply (X : M) (v : Outcome ι) : table ι X v = odds X (panel v) :=
  congrArg Complex.re (trace_mul_comm (panel v) X)

theorem table_sum (X : M) {κ : Type} [Fintype κ] (v : κ → Outcome ι) :
    ∑ i, table ι X (v i) = odds X (∑ i, panel (v i)) := by
  simp only [table_apply,map_sum]

theorem table_injective {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (eq : table ι A = table ι B) : A = B := by
  apply separate ha hb
  intro E he
  obtain ⟨v,hv⟩ := resolve (E := E) ⟨he.1,complement_density he⟩
  rw [← hv,← table_sum,← table_sum,eq]

theorem table_law {ρ : M} (hr : ρ ∈ densities ι) : Law (table ι ρ) where
  nonneg v := (valid v.property hr).1
  normalized κ _ v hv := by
    rw [table_sum,hv]
    change (ρ * 1).trace.re = _
    rw [Matrix.mul_one,hr.2,Complex.one_re]

/-- Exact classification, including qubits. A density is a conclusion
of the probability calculation. -/
theorem frame_iff (p : Outcome ι → ℝ) :
    Law p ↔ ∃! ρ : M, ρ ∈ densities ι ∧ table ι ρ = p := by
  constructor
  · intro hp
    obtain ⟨ρ,⟨hr,he⟩,_⟩ := hp.probability.born
    have eq : table ι ρ = p := by
      funext v
      rw [table_apply,← he (panel v) v.property,hp.single]
    refine ⟨ρ,⟨hr,eq⟩,fun σ h => ?_⟩
    exact table_injective h.1.1.isHermitian hr.1.isHermitian (h.2.trans eq.symm)
  · rintro ⟨ρ,⟨hr,rfl⟩,_⟩
    exact table_law hr

/-- The vector expression for the same probability. -/
theorem quadratic (X : M) (v : Outcome ι) :
    table ι X v = (star v.val ⬝ᵥ (X *ᵥ v.val)).re := by
  rw [table_apply]
  exact congrArg Complex.re (trace_ketbra X v.val)

end
end Theory.FrameTheory
