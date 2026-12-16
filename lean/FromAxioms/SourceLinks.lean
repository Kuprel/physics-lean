import FromAxioms.PhysicalConsequences
import FromAxioms.BitProtocols
import FromAxioms.NeutralTail

/-!
# The static and collision hypotheses of PhysicalConsequences

For the exact static response there must be no independent signal.
Only decay is used to eliminate the growing part. For the two soft
invariances, use a deflecting collision with a measured protocol for
three frame settings. No invariance of an amplitude is assumed.
-/
namespace FromAxioms.SourceLinks
open Filter Topology SourceNode BitProtocols ModelOperations PhysicalConsequences
  FiniteGap RadialModes NeutralTail
noncomputable section

variable {ι : Type*} (g : ι → ℝ) (meet : ι → ι → Prop)
  {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}
  (bit : Bit O) (a1 : A1 O) (a12 : A12 O)
  {Frame Protocol Event : Type*} (prob : Frame → Protocol → Event → ℝ)
  (a19 : A19 prob)

def deflections := ∀ i j, meet i j → ∃ C : SpinTwoDetector.Collision,
  realizes bit a1 prob (SpinTwoDetector.signal C (g i) (g j))

include a12 a19 in
theorem collision_tests (model : deflections g meet bit a1 prob) : CollisionTests g meet := by
  intro i j hij
  obtain ⟨C,h⟩ := model i j hij
  have eq := equal_couplings bit a1 a12 prob a19 C _ _ h
  have hq := (Forces.equivalence_principle_iff _ _ _ _ (g i) (g j)
    C.posA C.posB C.moving C.deflect).mpr eq
  refine ⟨C.A,C.B,C.k,C.angle,C.posA,C.posB,C.moving,C.deflect,fun q hmem => ?_⟩
  rcases hmem with rfl|hmem
  · exact hq.1
  · rw [Set.mem_singleton_iff] at hmem
    exact hmem.symm ▸ hq.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (B : E →ₗ[ℝ] E) (hs : Stable B) (F : Field B) (y : E)

/-- A source with zero boundary value has opposite coefficients
for the two exponentials of each positive mass. Reflection of the
vanishing growing sum therefore kills the outgoing sum too. -/
theorem reflect (zero : F.U 0 = 0) (r : ℝ) :
    outgoing B hs F y r =
      -(∑ i, growth B hs F y i * shape (-mass B hs i) (-r)) := by
  rw [outgoing,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have neg (m z : ℝ) : out m 0 z = -incoming m 0 z := by
    by_cases hm : m = 0 <;> simp [out,incoming,hm,neg_div]
  have mirror (m : ℝ) : shape (-m) (-r) = shape m r := by simp [shape]
  rw [weight,growth,zero,inner_zero_right,neg,mirror,mul_neg,neg_mul]

variable {Pair Screen : Type*} (T : StaticTest Pair Screen) (offset : ℝ)

def exact_force : Prop := ∀ᶠ r in atTop,
  T.bare T.pair r = offset + inner ℝ y (F.U r - r • F.J r) / r^2

include hs in
theorem decoupled (a24 : A24 T) (law : exact_force B F y T offset)
    (zero : F.U 0 = 0) : ∀ᶠ r in atTop, T.bare T.pair r = 0 := by
  have rapidZero : rapid (fun _ => 0) := fun n => by simp
  obtain ⟨bias,vanish⟩ := no_growth B hs F y (T.bare T.pair) (offset := offset)
    rapidZero (by simpa only [exact_force,add_zero] using law) a24
  filter_upwards [law,eventually_ge_atTop (0:ℝ)] with r hr hpos
  rw [hr,bias,expansion B hs F y r hpos,vanish]
  change 0 + (outgoing B hs F y r + 0) / r^2 = 0
  rw [reflect B hs F y zero,vanish]
  ring

include hs in
theorem static_response (a24 : A24 T) (law : exact_force B F y T offset)
    (s : Finset ι) (q : ι → E) (source : F.U 0 = ∑ i ∈ s, g i • q i) :
    StaticResponse T g := by
  intro off
  apply decoupled B hs F y T offset a24 law
  simp [source,off]

include hs a12 a19 in
theorem universal (a24 : A24 T) (a25 : A25 T) (law : exact_force B F y T offset)
    (s : Finset ι) (q : ι → E) (source : F.U 0 = ∑ i ∈ s, g i • q i)
    (network : ConnectedSpecies meet) (model : deflections g meet bit a1 prob) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, g i = c :=
  universal_from_signal T g a25 (static_response g B hs F y T offset a24 law s q source)
    meet network (collision_tests g meet bit a1 a12 prob a19 model)

end
end FromAxioms.SourceLinks
