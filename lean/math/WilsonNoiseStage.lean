import math.WilsonNoiseSize
import math.WilsonSmear

/-!
# A configuration with independent noise on finitely many links

`stage γ E P` is the law of a configuration x together with independent unitary matrices g_l with the
law γ on the links l in E. The field `part R S (g,x)` is the field of x with the factors g_l on the links
of S. If γ is invariant under the inverse, then so is the law of the pair if one factor g_l is replaced by
its inverse (`mirror`).
-/

set_option autoImplicit false

namespace Theory.WilsonNoise
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonBump Theory.WilsonSmear
open scoped Matrix Matrix.Norms.Frobenius Theory.WilsonPairNoise
noncomputable section

variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) {E : Finset Cell}

/-- The law of a configuration with independent noise on the links E. -/
def stage (γ : Measure (Uni N)) (E : Finset Cell) (P : Measure (Cell → G)) :
    Measure ((E → Uni N) × (Cell → G)) := (Measure.pi fun _ => γ).prod P

/-- The field with the noise on the links S. -/
def part (S : Finset E) (ω : (E → Uni N) × (Cell → G)) : Cell → Uni N :=
  dress (fun l => if l ∈ S then ω.1 l else 1) (field R ω.2)

/-- The inverse of the factor on the link l. -/
def mirror (l : E) (ω : (E → Uni N) × (Cell → G)) : (E → Uni N) × (Cell → G) :=
  (Function.update ω.1 l (ω.1 l)⁻¹,ω.2)

variable {R} {S : Finset E} {ω : (E → Uni N) × (Cell → G)}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem part_out {e : Cell} (h : ∀ l ∈ S, l.1 ≠ e) : part R S ω e = field R ω.2 e := by
  unfold part dress
  by_cases k : e ∈ E
  · rw [dite_eq_left k]
    dsimp only
    rw [ite_eq_right fun l => h _ l rfl,mul_one]
  · rw [dite_eq_right k]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem part_in {l : E} (h : l ∈ S) : part R S ω l.1 = field R ω.2 l.1 * ω.1 l := by
  unfold part dress
  rw [dite_eq_left l.2]
  dsimp only
  rw [ite_eq_left h]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem part_empty : part R (∅ : Finset E) ω = field R ω.2 :=
  funext fun _ => part_out fun l h => absurd h (notMem_empty l)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem part_all : part R (univ : Finset E) ω = dress ω.1 (field R ω.2) := by
  unfold part
  simp only [mem_univ,ite_true]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem part_mirror {l : E} (h : l ∉ S) : part R S (mirror l ω) = part R S ω := by
  unfold part mirror
  congr 1
  funext i
  split_ifs with k
  · exact Function.update_of_ne (fun q : i = l => h (q ▸ k)) _ _
  · rfl

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem part_insert {l : E} {e : Cell} (he : e ≠ l.1) :
    part R (insert l S) ω e = part R S ω e := by
  unfold part dress
  split_ifs with k
  · have q : (⟨e,k⟩ : E) ≠ l := fun q => he (congrArg Subtype.val q)
    simp only [mem_insert,q,false_or]
  · rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem mirror_same (l : E) : (mirror l ω).1 l = (ω.1 l)⁻¹ := Function.update_self _ _ _

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem part_cont (S : Finset E) : Continuous (part R S) := by
  have c : Continuous fun ω : (E → Uni N) × (Cell → G) => fun l => if l ∈ S then ω.1 l else 1 := by
    refine continuous_pi fun l => ?_
    split_ifs with h
    · exact (continuous_apply l).comp continuous_fst
    · exact continuous_const
  exact dress_cont.comp (((field_cont R).comp continuous_snd).prodMk c)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem mirror_cont (l : E) : Continuous (mirror (N := N) (G := G) l) :=
  (continuous_fst.update l ((continuous_apply l).comp continuous_fst).inv).prodMk continuous_snd

variable {γ : Measure (Uni N)} [IsProbabilityMeasure γ] {P : Measure (Cell → G)} [IsProbabilityMeasure P]

instance : IsProbabilityMeasure (stage γ E P) := by
  unfold stage
  infer_instance

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G] in
theorem mirror_law (hγ : MeasurePreserving (fun g => g⁻¹) γ γ) (l : E) :
    MeasurePreserving (mirror l) (stage γ E P) (stage γ E P) := by
  have a : MeasurePreserving (fun g : E → Uni N => fun i => if i = l then (g i)⁻¹ else g i)
      (Measure.pi fun _ => γ) (Measure.pi fun _ => γ) :=
    measurePreserving_pi _ _ (f := fun i g => if i = l then g⁻¹ else g) fun i => by
      by_cases h : i = l
      · simpa only [ite_eq_left h] using hγ
      · simp only [ite_eq_right h]
        exact MeasurePreserving.id γ
  have b := a.prod (MeasurePreserving.id P)
  have e : mirror l = Prod.map (fun g : E → Uni N => fun i => if i = l then (g i)⁻¹ else g i)
      (id : (Cell → G) → Cell → G) := by
    funext ω
    refine Prod.ext (funext fun i => ?_) rfl
    change Function.update ω.1 l (ω.1 l)⁻¹ i = if i = l then (ω.1 i)⁻¹ else ω.1 i
    by_cases h : i = l
    · subst h
      rw [Function.update_self,ite_eq_left rfl]
    · rw [Function.update_of_ne h,ite_eq_right h]
  rw [e]
  exact b

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G] in
theorem factor_law (l : E) : MeasurePreserving (fun ω : (E → Uni N) × (Cell → G) => ω.1 l)
    (stage γ E P) γ :=
  (measurePreserving_eval (fun _ : E => γ) l).comp measurePreserving_fst

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G] in
theorem state_law : MeasurePreserving (fun ω : (E → Uni N) × (Cell → G) => ω.2) (stage γ E P) P :=
  measurePreserving_snd

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem cont_strong {f : (E → Uni N) × (Cell → G) → Matrix N N ℂ} (h : Continuous f) :
    AEStronglyMeasurable f (stage γ E P) := (WilsonField.cont_int (stage γ E P) h).aestronglyMeasurable

end
end Theory.WilsonNoise
