import FromAxioms.ScalarLaboratory

/-!
# Physical tests for the scalar zero mode

Every paired insertion is a scalar multiple of the identity on the
laboratory tensor product. Its two skew generators exponentiate on
the common domain. The corresponding controlled readouts satisfy
the binary independence test for every input vector.
-/
namespace FromAxioms.ScalarControls
open Filter Topology Matrix ModelOperations LabInterference PulseStatistics
  TensorProduct LocalPairs ScalarLaboratory LaboratoryLimit LaboratoryCluster
  LocalVacuum WindowTests QubitFromModel QuantumConsequences QuantumTheory
noncomputable section

section Phase
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def gates (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Gates E :=
  {U | ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, U x = z • x}

theorem unitary {U : E ≃ₗ[ℂ] E} (h : U ∈ gates E) : preserves U := by
  obtain ⟨z,hz,e⟩ := h
  intro x y
  rw [e,e,inner_smul_left,inner_smul_right,← mul_assoc,mul_comm _ z,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one,one_mul]

def turn (z : ℂ) (t : ℝ) : E ≃ₗ[ℂ] E :=
  LinearEquiv.smulOfUnit (Units.mk0 (Complex.exp (z*t)) (Complex.exp_ne_zero _))

theorem apply_turn (z : ℂ) (t : ℝ) (v : E) :
    turn z t v = Complex.exp (z*t) • v := rfl

theorem generate (A : Module.End ℂ E) (z : ℂ) (hz : z.re = 0)
    (he : ∀ x, A x = z • x) : pulse (gates E) A := by
  refine ⟨turn z,fun t => ⟨_,?_,apply_turn _ _⟩,?_,fun x y => ?_⟩
  · simp [Complex.norm_exp,hz]
  · ext v
    simp [apply_turn]
  · simp only [apply_turn,he,inner_smul_right]
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul z).cexp.mul_const
      (inner ℂ x y))

theorem invariant {U : E ≃ₗ[ℂ] E} (h : preserves U) (x y : E) :
    output (U x) (U y) = output x y := by
  rw [output,output,lengths h]
  congr 1
  ext i j : 1
  rw [← map_add,← map_sub]
  fin_cases i <;> fin_cases j <;> exact h _ _

theorem independent {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}
    (D : Port O) {U V : E ≃ₗ[ℂ] E} (h : U ∈ gates E) :
    LabInterference.independent D U V := by
  intro x _ c _ a ha b hb h₁ h₂
  have e : c • V (U x) = U (c • V x) := by
    obtain ⟨z,_,hz⟩ := h
    rw [hz,hz,map_smul,smul_comm]
  rw [D.read _ hb,D.read _ ha,h₂,h₁,e,invariant (unitary h)]

end Phase

variable {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S systems H} {ops : Family systems}
  {rules : Rules M ops} {P : Samples ops ℂ}
  (s : State ℂ) (hs : approximable rules P s) (T : Translates s histories)

local notation "φ₀" => field (probes rules P) s hs T

theorem insertion (i : Unit) (f : Label) (x : s.Domain) :
    X s histories i f x = source f • x := by
  change s.representation (source f) x = _
  have e := s.representation.commutes (source f)
  exact congrArg (fun A : Module.End ℂ s.Domain => A x) e

theorem two (i j : Unit) (f g : Label) (x : s.Domain ⊗[ℂ] s.Domain) :
    pair φ₀ i j f g x = (source f * source g) • x := by
  change TensorProduct.map (X s histories i f) (X s histories j g) x = _
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [TensorProduct.map_tmul,insertion,insertion,← smul_tmul',tmul_smul,mul_smul]
  | add u v hu hv => rw [map_add,hu,hv,smul_add]

def controls : Controls φ₀ where
  ops _ _ := gates _
  unitary _ _ _ := unitary
  couple i j f g := by
    let z := source f * source g
    change pulse _ (pair φ₀ i j f g - pair φ₀ i j (star f) (star g)) ∧
      pulse _ (Complex.I • (pair φ₀ i j f g + pair φ₀ i j (star f) (star g)))
    constructor
    · apply generate _ (z - star z) (by simp)
      intro x
      rw [LinearMap.sub_apply,two,two,← reverse,← reverse,sub_smul]
      simp [z]
    · apply generate _ (Complex.I * (z + star z)) (by simp)
      intro x
      rw [LinearMap.smul_apply,LinearMap.add_apply,two,two,← reverse,← reverse,
        mul_smul Complex.I,add_smul]
      simp [z]

theorem no_signal (D : Port (ops 2)) : no_disturbance φ₀ (controls s hs T) D :=
  fun _ _ _ _ _ _ _ _ _ hu _ _ => independent D hu

/-- This instance includes the active test and controls. -/
def Realized (r : Rules M ops) :=
  ∃ (P : Samples ops ℂ) (D : Port (ops 2)) (s : State ℂ)
      (hs : approximable r P s) (T : Translates s histories),
    (0 < (s.mean (star (source first) * source first)).re) ∧
    Nonempty (SpacetimeFields.Tests (field (probes r P) s hs T) ()) ∧
    no_disturbance (field (probes r P) s hs T) (controls s hs T) D ∧
    ∀ i j f g, histories.sep f g →
      X s histories i f * X s histories j g = X s histories j g * X s histories i f

theorem from_rules (r : Rules M ops) : Realized r := by
  obtain ⟨P⟩ := samples r
  obtain ⟨⟨s,hs⟩,D,h⟩ := WindowTests.general_spin_statistics histories r P spanning
    (fun _ _ _ _ _ => rfl) (ScalarLaboratory.stationary r P) (energy r P _) (energy r P _)
  obtain ⟨T,law⟩ := h s hs
  have test := separated s hs T
  have ok := no_signal s hs T D
  have exchange := (law 0 (probes r P)).2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ⟨(),first,active s,⟨test⟩⟩ _ ok
  exact ⟨P,D,s,hs,T,active s,⟨test⟩,ok,fun i j f g sep => (exchange i j f g sep).1 ⟨0,rfl⟩⟩

open QuantumSystems MatrixLabs Reconstruction

theorem matrixRules : Rules model (observed dynamics) := by
  refine ⟨MatrixReconstruction.subspace,fun n _ => ⟨(labs.tests n).weight,rfl⟩,?_,
    fun _ h => ChartDevices.extend h,fun _ h => ChartDevices.paths h,?_⟩
  · rw [same_family]
    exact fun n _ => DeviceExample.idle n
  · rw [same_family]
    intro _ hk J ho hj
    have w := ChartDevices.wiring hk J ho hj
    exact ⟨w.states,w.read,fun n hn => (w.circuits n hn).before,w.pair⟩

/-- MapID general-spin-statistics, concrete spin-zero instance. -/
theorem concrete : Realized matrixRules := from_rules matrixRules

end
end FromAxioms.ScalarControls
