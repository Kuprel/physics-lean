import physics.ClockConditions
import physics.FrameConditions
import physics.SampleBounds

/-!
# Separating the six local laws

A20 and A23 use the same qubit evolution. A21 and A22 use the same
signed travel times, and A24 and A25 use the same spectrum. The three
experiments can be varied independently. No coupling between them or
claim about a simultaneous realization of A1–A19 is assumed here.
-/
namespace Theory.Axioms
noncomputable section
open Set Clock ModelOperations QuantumOperations
open scoped NNReal

inductive LocalLaw
  | frames | order | speed | clock | floor | copies

/-- Fix one qubit, a countable family of links, a single generator,
vacuum zero, and exact additive copies of the unit sample. -/
def LocalLaw.holds (D : ℝ → (family 2).changesˣ) (dt : ℝ → ℕ → ℝ)
    (dist : ℝ → ℕ → ℝ≥0) (S : Set ℝ) : LocalLaw → Prop
  | .frames => A20 (readings D)
  | .order => A21 dt
  | .speed => A22 dt dist
  | .clock => A23.readings (family 2) (fun t => operator (family 2) (interval D 0 t))
  | .floor => A24 (fun _ : Unit => S)
  | .copies => A25 (fun _ : Unit => S) 0 {1} (fun x n e => e = n * x)

/-- Each of A20 through A25 can fail on its own, even with both the
vacuum and the energy of one sample present in every spectrum. -/
theorem independent_local_laws (omitLaw : LocalLaw) :
    ∃ (D : ℝ → (family 2).changesˣ) (dt : ℝ → ℕ → ℝ) (dist : ℝ → ℕ → ℝ≥0) (S : Set ℝ),
      0 ∈ S ∧ 1 ∈ S ∧ ∀ law, LocalLaw.holds D dt dist S law ↔ law ≠ omitLaw := by
  obtain ⟨_,⟨D,hD,badClock,_⟩,⟨E,hE,badFrames,_⟩⟩ := independent_clock_laws
  let idle : ℝ → (family 2).changesˣ := fun _ => 1
  have frames : A20 (readings idle) := fun _ _ _ _ => rfl
  have clock : A23.readings (family 2) (fun t => operator (family 2) (interval idle 0 t)) := by
    simp only [idle, interval, inv_one, mul_one]
    exact A23.constant _
  let forward : ℝ → ℕ → ℝ := fun _ _ => 1
  let backward : ℝ → ℕ → ℝ := fun _ _ => -1
  let unit : ℝ → ℕ → ℝ≥0 := fun _ _ => 1
  let far : ℝ → ℕ → ℝ≥0 := fun _ n => n
  have order : A21 forward := fun _ _ => zero_le_one
  have speed : A22 forward unit := ⟨1,one_pos,fun _ _ => by norm_num [unit,forward]⟩
  have badOrder : ¬ A21 backward :=
    fun h => bounded_backwards.2 (fun _ _ => h 0 0)
  have reverse : A22 backward unit := ⟨1,one_pos,fun _ _ => by norm_num [unit,backward]⟩
  have badSpeed : ¬ A22 forward far := by
    rintro ⟨c,hc,h⟩
    exact positive_unbounded.2 ⟨c,hc,fun _ n => h 0 n⟩
  have floor : A24 (fun _ : Unit => Ici 0) := fun _ => bddBelow_Ici
  have copies : A25 (fun _ : Unit => Ici 0) 0 {1} (fun x n e => e = n * x) := by
    simpa only [zero_add] using (A25.additive_iff (a := 0) (samples := {1})).mpr
      (by simp)
  have badFloor := repeatable_unbounded.2
  have exactCopies : A25 (fun _ : Unit => univ) 0 {1} (fun x n e => e = n * x) :=
    fun x _ => repeatable_unbounded.1 x (mem_univ _)
  have finiteFloor : A24 (fun _ : Unit => Icc 0 1) := fun _ => bddBelow_Icc
  have badCopies : ¬ A25 (fun _ : Unit => Icc 0 1) 0 {1} (fun x n e => e = n * x) := by
    intro h
    obtain ⟨_,many⟩ := h 1 rfl
    obtain ⟨n,hn,e,he,rfl,_⟩ := many 2 1 one_pos
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [he.2]
  cases omitLaw
  case' frames => refine ⟨E,forward,unit,Ici 0,by simp,by simp,?_⟩
  case' order => refine ⟨idle,backward,unit,Ici 0,by simp,by simp,?_⟩
  case' speed => refine ⟨idle,forward,far,Ici 0,by simp,by simp,?_⟩
  case' clock => refine ⟨D,forward,unit,Ici 0,by simp,by simp,?_⟩
  case' floor => refine ⟨idle,forward,unit,univ,mem_univ _,mem_univ _,?_⟩
  case' copies => refine ⟨idle,forward,unit,Icc 0 1,⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩,?_⟩
  all_goals
    intro law
    cases law <;> simp [LocalLaw.holds] <;> assumption

end
end Theory.Axioms
