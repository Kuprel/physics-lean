import FromAxioms.BitProtocols
import FromAxioms.BoostedEnergy
import FromAxioms.NeutralTail
import FromAxioms.ObserverAction

/-!
# One bit and one stable sector for the static response and the action

The source declarations are the ones in axioms.txt. A19 concerns actual
events. Its applications below require a protocol for each tested
physical response. A22 is used on one generator. A23 to A26 use a
single neutral pair. The field equation, admissible vertices, signal
calibration and access to the experiments remain model hypotheses.
-/
namespace FromAxioms.SourceAction
open Filter Topology ModelOperations SourceNode BitProtocols EnergyCoupling
  FiniteGap KineticFrame ObserverAction MassiveExpansion Charges ChargeTests
  VacuumCurvature
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}
  (bit : Bit O) (a1 : A1 O) (a12 : A12 O)
  {Frame Protocol Event : Type*} (prob : Frame → Protocol → Event → ℝ)
  (a19 : A19 prob)

section Symbol
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Form X (Module.End ℝ H))

/-- A reference amplitude measures the distance to a known output.
The reference is the same in the two frames. -/
def symbolTests :=
  ∀ L, inertial L → ∀ (p : ObserverAction.Event X) (x y : H),
    realizes bit a1 prob (fun a _ =>
      let q := if a = 0 then p else L p
      (‖symbol K q.1 q.2 x - y‖ : ℂ))

include a12 a19 in
theorem symbol_invariant (model : symbolTests bit a1 prob K) : relativity K := by
  intro L hl p
  apply LinearMap.ext
  intro x
  let y := symbol K p.1 p.2 x
  let z := fun a : ℝ =>
    let q := if a = 0 then p else L p
    (‖symbol K q.1 q.2 x - y‖ : ℂ)
  have e := equal_rates bit a1 a12 prob a19 (z := z) (model L hl p x y)
    (fun _ => tendsto_const_nhds) 1 (.inl rfl)
  simpa [z,y,sub_eq_zero] using e

end Symbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E) (h : Stable B)
    {ι : Type*} (energy : ι → ℝ) (source : ι → E) (meet : ι → ι → Prop)

/-- Only one deflecting collision per edge. The two references can
be different protocols. No symmetry of measured readings is assumed. -/
def collisions := ∀ i j, meet i j →
  let x := normalized energy source i
  let y := normalized energy source j
  ∃ C : SpinTwoDetector.Collision,
    realizes bit a1 prob (SpinTwoDetector.signal C (exchange B h x x) (exchange B h x y)) ∧
    realizes bit a1 prob (SpinTwoDetector.signal C (exchange B h y x) (exchange B h y y))

include a12 a19 in
theorem common (links : ∀ i j, Relation.EqvGen meet i j)
    (model : collisions bit a1 prob B h energy source meet) (i j : ι) :
    residue B (normalized energy source i) = residue B (normalized energy source j) := by
  induction links i j with
  | rel i j hij =>
    obtain ⟨C,hx,hy⟩ := model i j hij
    exact equality_of_exchange B h (equal_couplings bit a1 a12 prob a19 C _ _ hx)
      (equal_couplings bit a1 a12 prob a19 C _ _ hy)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

variable {Pair Screen : Type*} (T : StaticTest Pair Screen)
  (a23 : A23 T) (a24 : A24 T) (a25 : A25 T) (a26 : A26 T)

include a12 a19 a23 a24 a25 a26 in
theorem total_energy (positive : ∀ i, 0 < energy i)
    (links : ∀ i j, Relation.EqvGen meet i j)
    (model : collisions bit a1 prob B h energy source meet)
    (F : RadialModes.Field B) (y : E) (offset : ℝ)
    (calibration : NeutralTail.observes B F y (T.bare T.pair) offset)
    (origin : ∃ j, F.U 0 = source j) :
    universalEnergy B h energy source ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, ∀ b, T.admissible T.pair b r →
      c ≤ r^2 * T.screened T.pair b r := by
  obtain ⟨_,_,_,pole,_,shield⟩ :=
    NeutralTail.observed_pair B h F y T calibration a23 a24 a25 a26
  obtain ⟨j,hj⟩ := origin
  rw [hj] at pole
  exact ⟨from_residues B h energy source positive
    (common bit a1 a12 prob a19 B h energy source meet links model) ⟨j,pole⟩,shield⟩

include a12 a19 in
theorem expansion {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {J : Type*} [Fintype J] (R : Sources J (Massive B))
    {m : ℕ} (hm : 0 < m) {q r : ℝ}
    (test₀ : BitProtocols.probe bit a1 prob (copies m (family q r)) 0)
    (test₁ : BitProtocols.probe bit a1 prob (copies m (family q r)) 1)
    (ok : ∀ i, allowed q r (R.vertex i))
    (K : Form X (Module.End ℝ (Massive B))) (hn : K.time = LinearMap.id)
    (measure : symbolTests bit a1 prob K) :
    law (FiniteGap.sector B h) R ∧ prediction (FiniteGap.sector B h) R K := by
  have H := effective_of_flux (FiniteGap.sector B h) R hm
    (flux bit a1 a12 prob a19 test₀) (flux bit a1 a12 prob a19 test₁) ok
  exact ⟨H,transfer _ _ H K hn (symbol_invariant bit a1 a12 prob a19 K measure)⟩

section Joint

/-- The same derived mass operator controls the pole, the bounded
remainder, and the expansion. Quantify over calibrations at the
selected minimizing configuration. -/
def predictions (V : E → ℝ) :=
  ∃ x₀ : E, let U := fun x => V (x₀+x)
    vacuum U ∧ ∃ hv : Stable (mass U), Response (mass U) hv ∧
    (∀ (ι : Type) (e : ι → ℝ) (s : ι → E) (meet : ι → ι → Prop),
      (∀ i, 0 < e i) → (∀ i j, Relation.EqvGen meet i j) →
      collisions bit a1 prob (mass U) hv e s meet →
      ∀ (F : RadialModes.Field (mass U)) (y : E) (offset : ℝ),
        NeutralTail.observes (mass U) F y (T.bare T.pair) offset →
        (∃ j, F.U 0 = s j) →
        universalEnergy (mass U) hv e s ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, ∀ b, T.admissible T.pair b r →
          c ≤ r^2 * T.screened T.pair b r) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (J : Type) [Fintype J] (R : Sources J (Massive (mass U)))
      (m : ℕ), 0 < m → ∀ q r,
      BitProtocols.probe bit a1 prob (copies m (family q r)) 0 →
      BitProtocols.probe bit a1 prob (copies m (family q r)) 1 →
      (∀ i, allowed q r (R.vertex i)) →
      ∀ K : Form X (Module.End ℝ (Massive (mass U))), K.time = LinearMap.id →
        symbolTests bit a1 prob K →
        law (FiniteGap.sector (mass U) hv) R ∧ prediction (FiniteGap.sector (mass U) hv) R K

include a12 a19 a23 a24 a25 a26 in
theorem leading_gravity_matter_action {Generator : Type*} (spectrum : Generator → Set ℝ)
    (a22 : A22 spectrum) (g : Generator) (V : E → ℝ)
    (realized : Set.range V ⊆ spectrum g) (closed : IsClosed (Set.range V))
    (smooth : ContDiff ℝ 2 V) : predictions bit a1 prob T V := by
  obtain ⟨x₀,hv⟩ := BoostedEnergy.ground spectrum a22 g V realized closed
  have hs := stable _ (smooth.comp (contDiff_const.add contDiff_id)) hv
  refine ⟨x₀,hv,hs,response _ hs,?_,?_⟩
  · exact fun _ e s rel => total_energy bit a1 a12 prob a19 _ hs e s rel T a23 a24 a25 a26
  · intro X _ _ J _ R m hm q r h₀ h₁ ok K hn measure
    exact expansion bit a1 a12 prob a19 _ hs R hm h₀ h₁ ok K hn measure

end Joint
end
end FromAxioms.SourceAction
