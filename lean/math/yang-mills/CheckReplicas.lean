import CheckCopies

/-!
# From four Wilson integrals to the Hamiltonian of the selected phase

Use the Euclidean paths from the two displaced lists in CheckCopies.
The uniform decay estimate on their increments is an explicit hypothesis.
The analytic and boundary properties used in this file are projections
of the November reconstruction in the public Wilson specification.

Cancellation on the open energy window first holds almost everywhere.
Continuity of the joint tempered distributions, together with full
support of the phase measure, carries it to the selected phase.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

section
open Hierarchy WilsonReplica WilsonTube WilsonDyadic Reconstruction
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {τ : ℝ}

def phaseWave (P : Phases T) (v : Fin n → T.Tag) (χ : T.Character)
    (z : Fin n → ℂ) (u : Fin n → Space) : ℂ :=
  (P.source χ).wave n z u (fun i => T.toLabel (v i).1 (v i).2)

def phaseSurface (P : Phases T) (v : Fin n → T.Tag) (χ : T.Character) :
    𝓢(Points n,ℂ) →L[ℂ] ℂ :=
  (P.source χ).surface n (fun i => T.toLabel (v i).1 (v i).2)

theorem phase_regular (P : Phases T) (v : Fin n → T.Tag) (χ : T.Character) :
    WilsonReplica.Regular (phaseWave P v χ) := by
  let w := fun i => T.toLabel (v i).1 (v i).2
  refine ⟨(P.source χ).continuous n w,(P.source χ).holomorphic n w,?_⟩
  intro δ hd
  obtain ⟨m,K,_,h⟩ := (P.source χ).sliceGrowth n w
  refine ⟨K*δ⁻¹^m,fun u z hz => ?_⟩
  obtain ⟨x,hx,e⟩ := pure_configuration (fun j => (z j).re) u
  have q : complexShift 1 (fun j => (z j).im) x = z := by
    funext i
    simp only [complexShift,e,one_mul,Complex.re_add_im]
  specialize h (fun j => (z j).im) δ hd hz x
  rw [q,hx] at h
  exact h

theorem phase_path (P : Phases T) (v : Fin n → T.Tag) (k : ℕ) (x : Points n)
    (y : Fin n → ℝ) (hy : StrictMono y) (e : ∀ i, time (x i) = y i) (χ : T.Character)
    (t : ℝ) (ht : 0 ≤ t) :
    phaseWave P v χ (tracePath y (stepTime k) t) (spatialPoints x) =
      T.correlation (some χ) v (x + t • velocities (stepTime k)) := by
  let z : Points n := x + t • velocities (stepTime k)
  have j := step_order k x (by simp_rw [e]; exact hy) ht
  have a : imaginaryTimes z = tracePath y (stepTime k) t := by
    funext i
    change (time (z i):ℂ) * Complex.I = _
    simp only [z,shifted_time,e,tracePath]
  have r := (P.source χ).euclidean n v z j
  rw [a,show spatialPoints z = _ from shifted_space x (stepTime k) t] at r
  exact r

end

section
open Hierarchy WilsonReplica WilsonTube WilsonDyadic Reconstruction
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {τ : ℝ}

theorem phase_grid (a : PhaseSquare T τ) (P : Phases T)
    (ht : 0 < τ) {k : ℕ} (hk : n = k+k) (v : Fin n → T.Tag) :
    GridEstimate T.phaseMeasure (phaseWave P v) (stepTime k) τ := by
  intro y hy u
  obtain ⟨x,hx,e⟩ := pure_configuration y u
  obtain ⟨A,hA,b⟩ := a _ _ hk v x (by simp_rw [e]; exact hy)
  refine ⟨A,hA,fun i j hj => ?_⟩
  rw [← hx]
  simp only [Increment,phase_path P v k x y hy e _ _ (mul_nonneg ht.le (grid_nonneg i j)),
    phase_path P v k x y hy e _ _ (mul_nonneg ht.le (Nat.cast_nonneg i))]
  exact b i j hj

theorem phase_integrable (h : T.Reconstructed) (P : Phases T)
    (ht : 0 < τ) (k : ℕ) (v : Fin n → T.Tag)
    (y : Fin n → ℝ) (hy : StrictMono y) (u : Fin n → Space) (i j : ℕ) :
    Integrable (fun χ => Increment
      (fun t => phaseWave P v χ (tracePath y (stepTime k) (τ*t)) u) i j ^ 2)
      T.phaseMeasure := by
  have := h.normalized
  obtain ⟨x,hx,e⟩ := pure_configuration y u
  have c (t : ℝ) (b : 0 ≤ t) : Continuous fun χ =>
      phaseWave P v χ (tracePath y (stepTime k) (τ*t)) u := by
    rw [← hx]
    have r := mul_nonneg ht.le b
    simp_rw [phase_path P v k x y hy e _ _ r]
    exact h.characterContinuity v _ (strict_separated
      (step_order k x (by simp_rw [e]; exact hy) r))
  exact ((((c _ (grid_nonneg i j)).sub (c _ (Nat.cast_nonneg i))).norm).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end

section
open Hierarchy WilsonReplica WilsonTube WilsonDyadic Reconstruction
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {τ : ℝ}

def waveSlice (P : Phases T) (v : Fin n → T.Tag) (χ : T.Character)
    (y : Fin n → ℝ) (r : ℝ) (x : Points n) : ℂ :=
  phaseWave P v χ (complexShift r y x) (spatialPoints x)

theorem waveSlice_continuous (P : Phases T) (v : Fin n → T.Tag) (χ : T.Character)
    (y : Fin n → ℝ) (hy : StrictMono y) (r : ℝ) (hr : 0 < r) :
    Continuous (waveSlice P v χ y r) :=
  (phase_regular P v χ).joint.comp_continuous (slice_coordinates r y) fun x =>
    ⟨shifted_tube r hr y hy x,mem_univ _⟩

theorem waveSlice_bounded (P : Phases T) (v : Fin n → T.Tag) (χ : T.Character)
    (y : Fin n → ℝ) (hy : StrictMono y) (r : ℝ) (hr : 0 < r) :
    ∃ A : ℝ, ∀ x, ‖waveSlice P v χ y r x‖ ≤ A := by
  have j : StrictMono fun i => r*y i := fun _ _ h => mul_lt_mul_of_pos_left (hy h) hr
  obtain ⟨δ,b,R,p,q⟩ := near_order 0 _ j
  obtain ⟨A,u⟩ := (phase_regular P v χ).bounded δ b
  refine ⟨A,fun x => u _ _ ?_⟩
  simpa [complexShift] using q 0 (by simpa using p)

theorem ae_waveSlice (h : T.Reconstructed) (P : Phases T)
    (ht : 0 < τ) (d : PhaseSquare T τ) {k : ℕ} (hk : n = k+k)
    {ψ : 𝓢(ℝ,ℂ)} (p : WilsonFrequency.InWindow (rate τ) ψ) (v : Fin n → T.Tag)
    (y : Fin n → ℝ) (hy : StrictMono y) :
    ∀ᵐ χ ∂T.phaseMeasure, ∀ r : ℝ, 0 < r → ∀ x : Points n,
      (∫ t : ℝ, 𝓕 ψ t * waveSlice P v χ y r (x + t • velocities (stepTime k))) = 0 := by
  have := h.normalized
  filter_upwards [ae_tube (phase_regular P v) (step_mono k n) ht
    (phase_integrable h P ht k v) (phase_grid d P ht hk v) p] with χ hχ r hr x
  have j : StrictMono fun i => r*y i := fun _ _ s => mul_lt_mul_of_pos_left (hy s) hr
  have e (t : ℝ) : complexShift r y (x + t • velocities (stepTime k)) =
      fun i => ((time (x i) + t*stepTime k i : ℝ):ℂ) + ((r*y i:ℝ):ℂ)*Complex.I := by
    funext i
    unfold complexShift
    rw [shifted_time]
  simp_rw [waveSlice,e,shifted_space]
  exact hχ (spatialPoints x) (fun i => time (x i)) _ j

end

section
open Hierarchy WilsonReplica WilsonTube WilsonDyadic Reconstruction
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {τ : ℝ}

/-- Continuity in the phase is required only for the joint boundary
distribution. In particular we need no atom at the selected phase. -/
theorem all_surfaces (h : T.Reconstructed) (P : Phases T) (ht : 0 < τ)
    (d : PhaseSquare T τ) {k : ℕ} (hk : n = k+k)
    {ψ : 𝓢(ℝ,ℂ)} (p : WilsonFrequency.InWindow (rate τ) ψ)
    (v : Fin n → T.Tag) (f : 𝓢(Points n,ℂ)) (χ : T.Character) :
    (∫ t : ℝ, 𝓕 ψ t * phaseSurface P v χ
      (SchwartzMoves.move (t • velocities (stepTime k)) f)) = 0 := by
  have := h.fullSupport
  let y := fun i : Fin n => (i.val : ℝ)
  have hy : StrictMono y := fun i j hij => Nat.cast_lt.mpr hij
  refine WilsonBoundary.everywhere (μ := T.phaseMeasure) (phaseSurface P v)
    (P.characterContinuity n (fun i => T.toLabel (v i).1 (v i).2))
    (𝓕 ψ) f (velocities (stepTime k)) ?_ χ
  filter_upwards [ae_waveSlice h P ht d hk p v y hy] with a ha
  exact WilsonBoundary.boundary (waveSlice_continuous P v a y hy)
    (waveSlice_bounded P v a y hy)
    ((P.source a).boundary n (fun i => T.toLabel (v i).1 (v i).2) y hy)
    (𝓕 ψ) f (velocities (stepTime k)) ha

theorem all_fields (h : T.Reconstructed) (P : Phases T) (ht : 0 < τ)
    (d : PhaseSquare T τ) {k : ℕ} (hk : n = k+k)
    {ψ : 𝓢(ℝ,ℂ)} (p : WilsonFrequency.InWindow (rate τ) ψ)
    (v : Fin n → T.Tag) (q : Fin n → YangMills.TestFunction) (χ : T.Character) :
    (∫ t : ℝ, 𝓕 ψ t * (P.phaseTheory χ).2.fields.vacuumExpectation
      (fun i => T.toLabel (v i).1 (v i).2) (shiftedTests k t q)) = 0 := by
  let u := fun i => T.toLabel (v i).1 (v i).2
  obtain ⟨f,hf,_⟩ := (P.source χ).tensor n u q
  have a := all_surfaces h P ht d hk p v f χ
  have e (t : ℝ) : phaseSurface P v χ (SchwartzMoves.move (t • velocities (stepTime k)) f) =
      (P.phaseTheory χ).2.fields.vacuumExpectation u (shiftedTests k t q) := by
    obtain ⟨g,hg,r⟩ := (P.source χ).tensor n u (shiftedTests k t q)
    have b : SchwartzMoves.move (t • velocities (stepTime k)) f = g :=
      SchwartzMap.ext fun x => (move_tensor q f hf k t x).trans (hg x).symm
    rw [b]
    exact r
  simp_rw [e] at a
  exact a

end

section
open Hierarchy WilsonReplica WilsonTube WilsonDyadic Reconstruction
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {τ : ℝ}

theorem translations_selected (P : Phases T) :
    ∀ z v, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation z) v = v := by
  let A := fun s : Σ H : HilbertSpace, WightmanTheory H T.labels =>
    ∀ z v, s.2.poincare.onLabels (s.2.poincare.pureTranslation z) v = v
  have b : A (P.phaseTheory T.selected) := (P.source T.selected).translations
  rw [P.selectedTheory] at b
  exact b

theorem selected_cancellation (h : T.Reconstructed) (P : Phases T)
    (ht : 0 < τ) (d : PhaseSquare T τ) (ψ : 𝓢(ℝ,ℂ))
    (p : WilsonFrequency.InWindow (rate τ) ψ) : FieldCancellation T ψ := by
  intro n k hk v q
  let A := fun s : Σ H : HilbertSpace, WightmanTheory H T.labels =>
    (∫ t : ℝ, 𝓕 ψ t * s.2.fields.vacuumExpectation
      (fun i => T.toLabel (v i).1 (v i).2) (shiftedTests k t q)) = 0
  have b : A (P.phaseTheory T.selected) := all_fields h P ht d hk p v q T.selected
  rw [P.selectedTheory] at b
  exact b

theorem gap_of_phase_square (h : T.Reconstructed) (P : Phases T)
    (ht : 0 < τ) (d : PhaseSquare T τ) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate τ)) :=
  gap_of_filters h (translations_selected P) (rate_pos ht) (selected_cancellation h P ht d)

open Wilson

/-- Exclusion from the actual Hamiltonian spectrum of the selected
phase using only a bound on the four finite lattice integrals. -/
theorem gap_of_finite {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    (h : T.Reconstructed) (P : Phases T) (s : Sampled T p)
    (l : ObservablePhases.Law D T) {ht : 0 < τ} (d : FiniteEstimate D p ht) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate τ)) :=
  gap_of_phase_square h P ht (phase_square h s l d)

end

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.ae_waveSlice
#print axioms WilsonPublicCheck.all_surfaces
#print axioms WilsonPublicCheck.selected_cancellation
#print axioms WilsonPublicCheck.gap_of_finite
