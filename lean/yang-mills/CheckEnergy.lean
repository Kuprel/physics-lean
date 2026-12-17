import CheckCompact

/-!
# The spectrum of a reconstructed Wilson phase

Take the closed support over all diagonal time-translation laws. The vacuum,
spectrum condition, and existence of a strictly positive energy are proved
separately from the isolation of zero. The latter has a time-domain test on
boundedly supported Hermitian observables. The first three clauses only use
the reconstruction and the nonfree trace test with linear insertions.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open FromAxioms MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

section
/-- Joint spectral support projected onto the time coordinate, with all limit points. -/
def energies (T : Hierarchy C) : Set ℝ :=
  closure (⋃ v : T.H.carrier, (energyLaw T v).support)

theorem energies_closed (T : Hierarchy C) : IsClosed (energies T) :=
  isClosed_closure

theorem support_subset (T : Hierarchy C) (v : T.H.carrier) :
    (energyLaw T v).support ⊆ energies T :=
  (subset_iUnion (fun w => (energyLaw T w).support) v).trans subset_closure

variable {T : Hierarchy C}

theorem vacuum_energy (h : T.Reconstructed) : 0 ∈ energies T := by
  let Ω := T.theory.fields.vacuum.val
  have d : T.theory.energyMomentum.diagonal Ω = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext z
    rw [h.axioms.w0.spectralRepresentation, ← T.theory.translationCompatibility,
      h.axioms.w2.vacuumInvariant, inner_self_eq_norm_sq_to_K, h.axioms.w1.domain.normalizedVacuum,
      charFun_dirac]
    simp
  apply support_subset T Ω
  rw [energyLaw,d,Measure.map_dirac,Measure.mem_support_iff_forall]
  intro U hu
  have m : time 0 ∈ U := mem_of_mem_nhds hu
  simp [m]

theorem energy_nonneg (h : T.Reconstructed) : energies T ⊆ Ici 0 := by
  apply closure_minimal _ isClosed_Ici
  apply iUnion_subset
  intro v
  apply Measure.support_subset_of_isClosed isClosed_Ici
  rw [energyLaw,mem_ae_iff,Measure.map_apply (show Measurable time by unfold time; fun_prop)
    measurableSet_Ici.compl]
  change T.theory.energyMomentum.diagonal v {p | ¬ 0 ≤ time p} = 0
  rw [← ae_iff]
  filter_upwards [cone_ae h v] with p hp
  exact (norm_nonneg _).trans (show ‖spatial p‖ ≤ time p from hp)

end

section
/-- Linearity of the first grade-four insertion on separated configurations.
This is a field of the November trace test. -/
def TraceLinear (T : Hierarchy C) : Prop :=
  ∀ (s : Option T.Character) {n : ℕ} (x : Points (n+1)),
    x ∈ WilsonFamily.separated (n+1) → ∀ v : Fin n → T.Tag,
    ∃ L : T.Field 4 →ₗ[ℂ] ℂ, ∀ a, L a = T.correlation s (Fin.cons ⟨4,a⟩ v) x

theorem timePair_separated {r : ℝ} (hr : 0 < r) :
    Hierarchy.timePair r ∈ WilsonFamily.separated 2 := by
  have e : Hierarchy.timePair r 0 ≠ Hierarchy.timePair r 1 := by
    intro eq
    have q := congrArg time eq
    change -(r/2) = r/2 at q
    linarith
  change Function.Injective _
  intro i j a
  fin_cases i <;> fin_cases j
  · rfl
  · exact (e a).elim
  · exact (e a.symm).elim
  · rfl

variable {T : Hierarchy C}

theorem trace_ne_zero (h : T.TraceTest) (lin : TraceLinear T) :
    T.centeredTrace ≠ 0 := by
  intro hz
  apply h.excludes []
  filter_upwards [self_mem_nhdsWithin] with r hr
  let tag : T.Tag := ⟨4,T.centeredTrace⟩
  obtain ⟨L,hL⟩ := lin (some T.selected) (n := 1) _ (timePair_separated hr)
    (fun _ => tag)
  have e : Fin.cons tag (fun _ : Fin 1 => tag) = (fun _ : Fin 2 => tag) := by
    funext i
    cases i using Fin.cases <;> simp
  have a := hL T.centeredTrace
  rw [show (⟨4,T.centeredTrace⟩ : T.Tag) = tag from rfl, e] at a
  calc
    T.traceTwo r = L T.centeredTrace := a.symm
    _ = 0 := by rw [hz,map_zero]
    _ = Hierarchy.wickProfile [] r := by simp [Hierarchy.wickProfile]

end

section
variable {T : Hierarchy C}

/-- The trace test rules out a one-dimensional reconstruction. The trace
operator need not be assumed to act nontrivially *on the vacuum*. -/
theorem excited_state (h : T.Reconstructed) (a : T.TraceTest) (lin : TraceLinear T) :
    ∃ x : T.H.carrier, x ≠ 0 ∧ ⟪T.theory.fields.vacuum.val,x⟫_ℂ = 0 := by
  have nz : T.toLabel 4 T.centeredTrace ≠ 0 := by
    rw [← map_zero (T.toLabel 4)]
    exact (h.injective 4).ne (trace_ne_zero a lin)
  obtain ⟨f,hf⟩ := h.faithful _ nz
  let A := T.theory.fields.field (T.toLabel 4 T.centeredTrace) f
  let Ω := T.theory.fields.vacuum
  by_cases v : (A Ω).val = 0
  · by_contra bad
    apply hf
    apply LinearMap.ext
    intro x
    let c := ⟪Ω.val,x.val⟫_ℂ
    have e : x = c • Ω := by
      apply Subtype.ext
      apply sub_eq_zero.mp
      change centered T x.val = 0
      exact of_not_not fun ne => bad ⟨_,ne,centered_orth h _⟩
    change A x = 0
    rw [e,map_smul,show A Ω = 0 from Subtype.ext v,smul_zero]
  exact ⟨_,v,a.centered f⟩

theorem positive_level (h : T.Reconstructed) (a : T.TraceTest) (lin : TraceLinear T) :
    ∃ e ∈ energies T, 0 < e := by
  obtain ⟨v,hv,vo⟩ := excited_state h a lin
  obtain ⟨e,he,es⟩ := positive_energy T h v hv vo
  exact ⟨e,support_subset _ _ es,he⟩

end

/-- This is the time-domain estimate, with no supplied spectral parameter. -/
def CommonTime (T : Hierarchy C) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ y : T.H.carrier, LocalSignal T y → y ≠ 0 → Changes T τ y

theorem energies_gap (T : Hierarchy C) :
    (∃ Δ : ℝ, 0 < Δ ∧ Disjoint (energies T) (Ioo 0 Δ)) ↔ (spectrum T).Gap := by
  refine Iff.trans ?_ ((mass_criterion T).trans (spectrum T).criterion.symm)
  constructor
  · rintro ⟨d,hd,a⟩
    exact ⟨d,hd,fun v _ he hv => disjoint_left.mp a (support_subset _ v hv) he⟩
  · rintro ⟨d,hd,a⟩
    refine ⟨d,hd,disjoint_left.mpr ?_⟩
    have sub : energies T ⊆ (Ioo 0 d)ᶜ := by
      apply closure_minimal _ isOpen_Ioo.isClosed_compl
      exact iUnion_subset fun x e hx he => a x e he hx
    exact fun e he => sub he

/-- Same vacuum, same Hilbert space, same spectral resolution throughout. -/
theorem spectral_clauses {T : Hierarchy C} (h : T.Reconstructed) (tr : T.TraceTest)
    (lin : TraceLinear T) :
    (0 ∈ energies T ∧ energies T ⊆ Ici 0 ∧ (∃ e ∈ energies T, 0 < e) ∧
      ∃ Δ : ℝ, 0 < Δ ∧ Disjoint (energies T) (Ioo 0 Δ)) ↔ CommonTime T := by
  rw [energies_gap T,local_criterion h]
  exact ⟨fun u => u.2.2.2, fun u => ⟨vacuum_energy h,energy_nonneg h,positive_level h tr lin,u⟩⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.excited_state
#print axioms WilsonPublicCheck.spectral_clauses
