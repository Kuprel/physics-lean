import FromAxioms.LaboratoryCalibration

/-!
# Compactness and the operational test hypotheses H020–H027

On a spanning state space with A12, compactness of the observed tests
is equivalent to exact test closure. The proof uses a basis chosen from
the preparations. A compact setting space can then be constructed.
A finite list of fixed tests preceded only by onto controls cannot
supply A12 on a nonempty normalized system.
-/
namespace FromAxioms.EffectReadings
noncomputable section
open Set ModelOperations SourceNode LaboratoryCalibration BitTestLimits

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)

def Complete : Prop := ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) → e ∈ O.effects

theorem mixtures (full : Complete O) : measurement_mixtures O := by
  intro e he f hf p q hp hq sum
  apply full
  intro x hx
  exact (convex_Icc (0:ℝ) 1) (O.valid e he hx) (O.valid f hf hx) hp hq sum

/-- H022 follows from completeness even when the preparations span
only a proper subspace. -/
theorem compact (full : Complete O) : IsCompact (readings O '' O.effects) := by
  have eq : O.effects = {e : Module.Dual ℝ W | MapsTo e O.states (Icc (0 : ℝ) 1)} :=
    Set.ext fun e => ⟨O.valid e,full e⟩
  rw [eq]
  exact valid_readings O.states

theorem closure_iff (spans : Submodule.span ℝ O.states = ⊤) (a12 : A12 O) :
    ClosedTests O ↔ IsCompact (readings O '' O.effects) :=
  ⟨fun closed => compact O ((exact_iff O a12.approx).mp closed),closed_tests O spans⟩

/-- H024 and H026 for a compact parameter space of measured responses.
This parameterizes the observations. -/
theorem settings (spans : Submodule.span ℝ O.states = ⊤)
    (hc : IsCompact (readings O '' O.effects)) :
    ∃ d : ↥(readings O '' O.effects) → Module.Dual ℝ W,
      CompactSpace ↥(readings O '' O.effects) ∧ O.effects = range d ∧
      ∀ x ∈ O.states, Continuous fun i => d i x := by
  choose d hd eq using fun i : ↥(readings O '' O.effects) => i.property
  refine ⟨d,isCompact_iff_compactSpace.mp hc,?_,?_⟩
  · ext e
    constructor
    · intro he
      let i : ↥(readings O '' O.effects) := ⟨_,mem_image_of_mem (readings O) he⟩
      exact ⟨i,LinearMap.ext_on spans fun x hx => congrFun (eq i) ⟨x,hx⟩⟩
    · rintro ⟨i,rfl⟩
      exact hd i
  · intro x hx
    have read : (fun i => d i x) = (fun i => i.val (⟨x,hx⟩ : O.states)) :=
      funext fun i => congrFun (eq i) ⟨x,hx⟩
    rw [read]
    exact (continuous_apply _).comp continuous_subtype_val

/-- A finite menu followed by arbitrary choices of reversible settings
misses some constant probability even to arbitrary accuracy. This rules
out only the precomposition interpretation of H025. -/
theorem finite_menu {I : Type*} [Finite I] (e : I → Module.Dual ℝ W)
    (w : Module.Dual ℝ W) (norm : ∀ x ∈ O.states, w x = 1) (inhabited : O.states.Nonempty)
    (menu : ∀ f ∈ O.effects, ∃ i, ∃ g ∈ O.changes, ∀ x ∈ O.states, f x = e i (g x)) :
    ¬A12 O := by
  intro a12
  obtain ⟨x,hx⟩ := inhabited
  let Y := range fun i => e i x
  have fin : Y.Finite := finite_range _
  apply (Icc_infinite (zero_lt_one : (0:ℝ) < 1))
  apply fin.subset
  intro r hr
  rw [← fin.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have valid : MapsTo (r • w) O.states (Icc (0:ℝ) 1) := by
    intro y hy
    simpa only [LinearMap.smul_apply,smul_eq_mul,norm y hy,mul_one] using hr
  obtain ⟨f,hf,close⟩ := a12.approx _ valid ε hε
  obtain ⟨i,g,hg,eq⟩ := menu f hf
  obtain ⟨y,hy,act⟩ := (O.onto g hg).symm.subset hx
  refine ⟨_,mem_range_self i,?_⟩
  rw [dist_comm,Real.dist_eq]
  simpa only [eq y hy,act,LinearMap.smul_apply,smul_eq_mul,norm y hy,mul_one] using close y hy

end
end FromAxioms.EffectReadings
