import FromAxioms.KineticFrame
import FromAxioms.ProbeModels
import FromAxioms.MassiveExpansion

/-!
# A nonzero realization of the leading-action calculation

The fluctuation space can be any real Hilbert space. Use squared norm as
the energy and compute the second variation. For an arbitrary normalized
quadratic kinetic symbol passing the one-speed frame comparison, identify
the variational equation with the one solved by the massive expansion.
Construct six sources in the five sectors and check their symmetries.
-/
namespace FromAxioms.FieldRealization
open FiniteGap MassiveExpansion ActionBasis KineticFrame
  ModelOperations TransitionMeter Charges ChargeTests ProbeModels
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (x : E) := ‖x‖^2

theorem smooth : ContDiff ℝ 2 (energy (E := E)) := contDiff_id.norm_sq ℝ

omit [InnerProductSpace ℝ E] in
theorem ground (x : E) : energy (0:E) ≤ energy x := by
  simp [energy]

def sector (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Gap E where
  D := (2:ℝ) • LinearMap.id
  d := 2
  positive := by norm_num
  bound x := by simp [real_inner_smul_left]

instance regular [CompleteSpace E] : (sector E).Regular where
  complete := inferInstance
  continuous := by change Continuous (fun x : E => (2:ℝ) • x); fun_prop

theorem second (x y : E) :
    fderiv ℝ (fderiv ℝ energy) 0 x y = inner ℝ ((sector E).D x) y := by
  unfold energy
  rw [fderiv_norm_sq]
  have e : (2:ℕ) • (⇑(innerSL ℝ (E := E))) =
      ⇑((2:ℕ) • (innerSL ℝ (E := E))) := rfl
  rw [e,ContinuousLinearMap.fderiv]
  simp [sector,two_smul,inner_add_left]
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def equation (K : Form X (Module.End ℝ E)) (t : ℝ) (p : X) (x y : E) :=
  ∀ v, fderiv ℝ (fderiv ℝ energy) 0 y v = inner ℝ (x + symbol K t p y) v

theorem equation_iff (K : Form X (Module.End ℝ E)) (hn : K.time = LinearMap.id)
    (h : agrees K) (t : ℝ) (p : X) (x y : E) :
    equation K t p x y ↔ (sector E).solves x (t^2 - ‖p‖^2) y := by
  have hd : (sector E).d / 2 = 1 := by norm_num [sector]
  simp only [equation,second,forced K h,hn,LinearMap.smul_apply,LinearMap.id_apply,
    Gap.solves,hd,mul_one]
  exact ⟨ext_inner_right ℝ,fun e v => congrArg (fun u => inner ℝ u v) e⟩

def vertex : Fin 6 → Word :=
  ![boson 0 0 0 1, boson 0 0 2 0, kinetic .Q, boson 1 2 0 0,
    boson 2 0 0 0, mass .Q .U 1 0]

theorem symmetries (i : Fin 6) : allowed (2/3) (-1) (vertex i) := by
  have hq : charge (2/3) (-1) (vertex i) = 0 := by
    fin_cases i <;> norm_num [charge,vertex,boson,kinetic,mass,MatterVertices.y,
      HiggsTerms.left,HiggsTerms.right,down]
  refine ⟨?_,(ActionCovariance.balanced_iff _).mpr ?_,
    (ActionCovariance.strength_iff _).mpr ?_,fun θ => by simp [hq,ChiralMeasure.rotation]⟩
  · fin_cases i <;> decide
  · fin_cases i <;> norm_num [slots,Nat.even_iff,vertex,boson,kinetic,mass]
  · fin_cases i <;> norm_num [traceTest,vertex,boson,kinetic,mass]

def sources (x : E) : Sources (Fin 6) E where
  vertex := vertex
  source _ := x
  readout _ := Complex.ofRealCLM.comp (innerSL ℝ x)

variable [CompleteSpace E]

theorem elimination {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}
    (x : E) (D : Meter O) :
    law (sector E) (sources x) := by
  have h := construct D 1
  exact effective _ _ D (m := 1) one_pos
    ((SoftDetector.compatible D _ _).mp h.1) ((SoftDetector.compatible D _ _).mp h.2) symmetries

omit [CompleteSpace E] in
theorem signal (x : E) (hx : x ≠ 0) :
    (∀ i, (sector E).solves ((sources x).source i) ((1*1)^2) x) ∧
      0 < (observable (sources x) 1 1 (fun _ => x)).re := by
  constructor
  · intro i
    norm_num [Gap.solves,sector,sources,two_smul]
  · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp [observable,MassiveExpansion.measure,sources,ActionSeries.weight,innerSL_apply_apply]
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    exact pow_pos hp _

/-- The same energy, local sources and detector model work in any
Hilbert dimension. This is an instance of the action law. -/
theorem leading_gravity_matter_action (x : E) :
    ContDiff ℝ 2 (energy (E := E)) ∧ (∀ u : E, energy (0:E) ≤ energy u) ∧
    (∀ K : Form X (Module.End ℝ E), K.time = LinearMap.id → agrees K →
      ∀ t p, t^2 - ‖p‖^2 ∈ Set.Icc (0:ℝ) 1 → ∃! y, equation K t p x y) ∧
    (∀ i, allowed (2/3) (-1) (vertex i)) ∧ law (sector E) (sources x) := by
  obtain ⟨D,_,_,_⟩ := ProbeModels.concrete
  refine ⟨smooth,ground,fun K hn h t p ht => ?_,symmetries,elimination x D⟩
  simp_rw [equation_iff K hn h]
  exact (sector E).eliminate x ht

/-- One explicit laboratory with a nonzero readout and no free field,
kinetic, charge, or source parameters. -/
theorem concrete :
    let K := canonical (Y := EuclideanSpace ℝ (Fin 3)) (LinearMap.id : Module.End ℝ ℝ)
    agrees K ∧
    (∀ t p, t^2 - ‖p‖^2 ∈ Set.Icc (0:ℝ) 1 → ∃! y, equation K t p 1 y) ∧
    law (sector ℝ) (sources 1) ∧
    (∀ i, (sector ℝ).solves ((sources 1).source i) ((1*1)^2) 1) ∧
    0 < (observable (sources (1:ℝ)) 1 1 (fun _ => 1)).re := by
  intro K
  have h := leading_gravity_matter_action (X := EuclideanSpace ℝ (Fin 3)) (1:ℝ)
  have ha : agrees K := KineticFrame.compatible _
  exact ⟨ha,h.2.2.1 K rfl ha,h.2.2.2.2,signal _ one_ne_zero⟩

end
end FromAxioms.FieldRealization
