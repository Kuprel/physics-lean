import math.CompleteReadouts
import math.OperationalProperties

/-!
# Complete binary readouts from a single nonconstant coordinate

Only the range of one linear functional needs to attain its endpoints.
In a finite table this follows from compactness of the projected image.
-/
namespace Theory.SharpReadout
noncomputable section
open Set CompleteReadouts ModelOperations OperationalProperties

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)
  (w : Module.Dual ℝ V) (unit : ∀ z ∈ O.states, w z = 1)
  (comp : ∀ g ∈ O.effects, w-g ∈ O.effects)
  (approx : Approximation O) (attain : Attainment O)

include unit comp approx attain

/-- Geometric criterion for a complete binary readout, without any
coordinates or a topology on the ambient space. -/
theorem binary_iff : Nonempty (Complete O 2) ↔
    ∃ p : Module.Dual ℝ V, ∃ x ∈ O.states, ∃ y ∈ O.states,
      p x < p y ∧ ∀ z ∈ O.states, p z ∈ Icc (p x) (p y) := by
  constructor
  · rintro ⟨Q⟩
    refine ⟨Q.p 0,Q.x 1,Q.state 1,Q.x 0,Q.state 0,?_⟩
    simp only [Q.exact_on,Fin.zero_ne_one,↓reduceIte]
    exact ⟨zero_lt_one,fun z hz => O.valid _ (Q.test 0) hz⟩
  · rintro ⟨p,x,hx,y,hy,lt,bounds⟩
    have pos := sub_pos.mpr lt
    let e := (p y - p x)⁻¹ • (p - p x • w)
    have score (z) (hz : z ∈ O.states) :
        e z = (p z - p x) / (p y - p x) := by
      simp [e,unit z hz,div_eq_inv_mul]
    have valid : MapsTo e O.states (Icc 0 1) := by
      intro z hz
      rw [score z hz]
      exact ⟨div_nonneg (sub_nonneg.mpr (bounds z hz).1) pos.le,
        (div_le_one pos).mpr (sub_le_sub (bounds z hz).2 le_rfl)⟩
    have ex : e x = 0 := by simp [score x hx]
    have ey : e y = 1 := by rw [score y hy,div_self pos.ne']
    obtain ⟨g,hg,gx,gy⟩ := approx.distinguish attain valid hx hy ex ey
    refine ⟨⟨![y,x],![g,w - g],?_,?_,?_,?_⟩⟩
    · intro j
      fin_cases j
      · exact hy
      · exact hx
    · intro j
      fin_cases j
      · exact hg
      · exact comp _ hg
    · intro j k
      fin_cases j <;> fin_cases k <;> simp [gx,gy,unit x hx,unit y hy]
    · intro z hz
      simp [Fin.sum_univ_two,unit z hz]

/-- A compact list of separating coordinates provides both endpoints.
Repeated or constant entries in the list cause no difficulty. -/
theorem finite {n : ℕ} (p : Fin n → Module.Dual ℝ V)
    (s : O.states → Fin n → ℝ) (read : ∀ x i, p i x.val = s x i)
    (compact : IsCompact (range s)) (sep : Function.Injective s)
    [Nontrivial O.states] : Nonempty (Complete O 2) := by
  obtain ⟨a,b,diff⟩ := exists_pair_ne O.states
  have ne : s a ≠ s b := sep.ne diff
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨_,⟨x,rfl⟩,low⟩ := compact.exists_isMinOn (range_nonempty _) (continuous_apply i).continuousOn
  obtain ⟨_,⟨y,rfl⟩,high⟩ := compact.exists_isMaxOn (range_nonempty _) (continuous_apply i).continuousOn
  have bounds (z : O.states) : p i z.val ∈ Icc (p i x.val) (p i y.val) := by
    rw [read,read,read]
    exact ⟨low (mem_range_self z),high (mem_range_self z)⟩
  apply (binary_iff O w unit comp approx attain).mpr
  refine ⟨p i,x.val,x.property,y.val,y.property,?_,fun z hz => bounds ⟨z,hz⟩⟩
  by_contra! le
  apply hi
  rw [← read,← read]
  linarith [(bounds a).1,(bounds b).1,(bounds a).2,(bounds b).2]
end
end Theory.SharpReadout
