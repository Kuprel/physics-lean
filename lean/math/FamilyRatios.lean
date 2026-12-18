import math.FamilyThreshold

/-!
# The same CP-violating mixing matrix at different mass ratios
-/
namespace Theory.FamilyMixing
noncomputable section
open Matrix YukawaSpectrum MassRephasing QuarkPhase
open scoped ComplexConjugate ComplexOrder

/-- Positive spectra whose ratios are separated for every labeling. -/
def spread : Fin 3 → ℝ := ![1,2,4]
def narrow : Fin 3 → ℝ := ![3,4,5]

theorem spread_simple : Function.Injective spread := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [spread]

theorem narrow_simple : Function.Injective narrow := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [narrow]

theorem ratios {i j : Fin 3} (h : i ≠ j) (k l : Fin 3) :
    spread i / spread j ≠ narrow k / narrow l := by
  have h₁ : spread i / spread j ≤ 1/2 ∨ 2 ≤ spread i / spread j := by
    fin_cases i <;> fin_cases j <;> norm_num [spread] at *
  have h₂ : 1/2 < narrow k / narrow l ∧ narrow k / narrow l < 2 := by
    fin_cases k <;> fin_cases l <;> norm_num [narrow]
  exact h₁.elim (fun h => (h.trans_lt h₂.1).ne) (fun h => (h₂.2.trans_le h).ne')

theorem mass_ratio (u : Sector 3) {v : ℝ} (hv : 0 < v) (i j : Fin 3) :
    mass v u.Y i / mass v u.Y j = singular u.Y i / singular u.Y j := by
  unfold mass
  rw [mul_div_mul_left _ _ (by positivity : v / Real.sqrt 2 ≠ 0)]

/-- Keep the down sector, the common vacuum scale and the charged-current
matrix fixed. Every ratio between distinct up masses changes. -/
theorem nonunique :
    ∃ u u' d : Sector 3,
      mixing u.bases d.bases = exampleMatrix ∧
      mixing u'.bases d.bases = exampleMatrix ∧
      violates exampleMatrix ∧
      (∀ v : ℝ, 0 < v → ∀ i j : Fin 3, i ≠ j →
        mass v u.Y i / mass v u.Y j ≠ mass v u'.Y i / mass v u'.Y j) ∧
      (∃ e : Equiv.Perm (Fin 3), ∀ i, singular u.Y i = spread (e i)) ∧
      (∃ e : Equiv.Perm (Fin 3), ∀ i, singular u'.Y i = narrow (e i)) := by
  have id : (1 : Mat 3)ᴴ * 1 = 1 := by simp
  obtain ⟨u,hu,e,he⟩ := realize (fun i => by fin_cases i <;> norm_num [spread]) spread_simple id
  obtain ⟨u',hu',f,hf⟩ := realize (fun i => by fin_cases i <;> norm_num [narrow]) narrow_simple id
  obtain ⟨d,hd⟩ := arbitrary_left QuarkPhase.physical.1
  refine ⟨u,u',d,by simp [mixing,hu,hd],by simp [mixing,hu',hd],example_violates,?_,⟨e,he⟩,⟨f,hf⟩⟩
  intro v hv i j hij
  rw [mass_ratio u hv, mass_ratio u' hv, he, he, hf, hf]
  exact ratios (e.injective.ne hij) _ _

end
end Theory.FamilyMixing
