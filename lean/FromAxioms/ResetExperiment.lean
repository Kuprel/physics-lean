import FromAxioms.ResetBilinear

/-!
# One experiment determines both the information and the area

The two output covariances give the probabilities of the occupation
test. Their average provides the stress in the focusing equation.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap
open Fano NullSlab

def detector (f : H) (Q : Form) : ℝ := 1/4 + (Q f f).re / 2

def table (f : H) (b y : Bool) : ℝ :=
  let p := detector f (prepared f b)
  if y then p else 1-p

def actualError (f : H) := error (uniform Bool) (table f) id
def actualInfo (f : H) := information (uniform Bool) (table f)

theorem table_eq (f : H) (hn : ⟪f,f⟫_ℂ = 1) : table f = response := by
  funext b y
  cases b <;> cases y <;> norm_num [table,detector,occupied f hn,response,click]

theorem unaffected (f u v : H) (hu : ⟪f,u⟫_ℂ = 0) (hv : ⟪f,v⟫_ℂ = 0) (b : Bool) :
    prepared f b u v = vacuumPair u v := by
  simp [prepared,rest,hu,hv]

structure Realization (f : H) (S : Set H) (M : Rep) : Prop where
  ground : VacuumOn M (tests f S)
  mode : Mode (lowerOp M f)
  gate : ∀ b, star (swapGate (lowerOp M f)) * swapGate (lowerOp M f) = 1 ∧
    swapGate (lowerOp M f) * star (swapGate (lowerOp M f)) = 1 ∧
    reduced (lowerOp M f) b = reset (lowerOp M f) b
  normalized : ∀ b, M.ω (reset (lowerOp M f) b 1) = 1
  positive : ∀ b Z, ∃ t : ℝ, 0 ≤ t ∧ M.ω (reset (lowerOp M f) b (star Z * Z)) = t
  correlations : ∀ b, ∀ u ∈ S, ∀ v ∈ S,
    M.ω (reset (lowerOp M f) b (M.create v * lowerOp M u)) = prepared f b u v
  read : ∀ b, M.ω (reset (lowerOp M f) b ((1/4:ℂ) • 1 +
    (1/2:ℂ) • (star (lowerOp M f) * lowerOp M f))) = (table f b true : ℂ)

theorem realize (f : H) (hn : ⟪f,f⟫_ℂ = 1) (S : Set H) (hs : S.Finite) :
    ∃ M : Rep, Realization f S M := by
  obtain ⟨M,hv,hm,h⟩ := simultaneous f hn S hs
  refine ⟨M,hv,hm,dilation hm,fun b => ?_,fun b => (h b).2.1,fun b => (h b).2.2,fun b => ?_⟩
  · rw [(h b).1,M.unit]
  · rw [effect hm,map_smul,M.unit,smul_eq_mul,mul_one,table_eq f hn]
    rfl

def fieldPencil (G ℏ R : ℝ) : Pencil :=
  { solution G ℏ R with T := stressOf (mixture (orbital R)) ℏ }

theorem fieldFocus {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) :
    Focusing G (fieldPencil G ℏ R) := by
  have h := focus hg hh hr
  have ht : Set.EqOn (fieldPencil G ℏ R).T (solution G ℏ R).T (Icc (0:ℝ) 1) :=
    fun _ hs => (sourced hr (mean_pattern hr) hs G ℏ).2
  refine ⟨h.area,fun s hs => ?_,?_,h.contracting⟩
  · rw [ht hs]
    exact h.ray s hs
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (T_cont G ℏ hr).congr ht

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

def fieldLoss (G ℏ R : ℝ) :=
  area μ (fun _ => fieldPencil G ℏ R) 0 - area μ (fun _ => fieldPencil G ℏ R) 1

structure LinkedExperiment (G ℏ R η : ℝ) : Prop where
  data : Experiment μ G ℏ R η
  finite : ∀ S : Set H, S.Finite → ∃ M : Rep, Realization (orbital R) S M
  remote : ∀ u v, ⟪orbital R,u⟫_ℂ = 0 → ⟪orbital R,v⟫_ℂ = 0 →
    ∀ b, prepared (orbital R) b u v = vacuumPair u v
  per_bit : ∀ b s, s ∈ Icc (0:ℝ) 1 →
    stressOf (prepared (orbital R) b) ℏ s = (fieldPencil G ℏ R).T s
  geometry : Sheet G ℏ μ (fun _ => fieldPencil G ℏ R)
  trials : (∀ b y, 0 ≤ table (orbital R) b y) ∧ (∀ b, ∑ y, table (orbital R) b y = 1)
  error : actualError (orbital R) = 1/4
  information : 0 < advantage ∧ advantage ≤ actualInfo (orbital R)
  violation : 0 < fieldLoss μ G ℏ R / (4*G*ℏ) ∧
    fieldLoss μ G ℏ R / (4*G*ℏ) < actualInfo (orbital R)

/-- One pair of locally prepared covariances, arbitrarily small area loss
in entropy units and fixed nonzero information at error probability 1/4. -/
theorem physical_counterexample {ℏ η : ℝ} (hh : 0 < ℏ) (he : 0 < η) :
    ∃ R G, LinkedExperiment μ G ℏ R η ∧ fieldLoss μ G ℏ R / (4*G*ℏ) < η := by
  obtain ⟨R,G,h,hl⟩ := counterexample μ hh he
  have hr := h.range
  have hn := orbital_unit hr
  have ht := table_eq _ hn
  have hi : actualInfo (orbital R) = info := by rw [actualInfo,ht]; rfl
  refine ⟨R,G,⟨h,realize _ hn,unaffected _,?_,?_,?_,?_,?_,?_⟩,hl⟩
  · intro b s hs
    have hp : Pattern R (prepared (orbital R) b) := fun _ ha => odd_exact hr ha b
    exact (sourced hr hp hs G ℏ).2.trans (sourced hr (mean_pattern hr) hs G ℏ).2.symm
  · exact ⟨Eventually.of_forall (fun _ => fieldFocus h.coupling hh hr),
      integrable_const _,integrable_const _,integrable_const _⟩
  · rw [ht]
    exact h.trials
  · rw [actualError,ht]
    exact h.error
  · rw [hi]
    exact h.information
  · rw [hi]
    exact h.violation


end
end FromAxioms.LocalReset
