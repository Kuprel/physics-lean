import FromAxioms.MeasuredBall
import FromAxioms.SphereRecovery

/-!
# Pole stabilizers of the measured one-bit controls

Use the image of the available devices. Counting gives odd dimension
before any two-bit interaction bound is used. Work in the closure of
the path component of the identity, since additional components can
contain reflections. Identify the entire subgroup fixing a chosen pole.
-/

namespace FromAxioms
noncomputable section
open Set Matrix ThreeDimensions Turns G2Form SphereWeights SphereFrame
  StateCount Laboratory Reconstruction QuantumTheory ManyTables SourceNode
open scoped Matrix.Norms.Elementwise

namespace ObservedTurns

abbrev Mat (n : ℕ) := Matrix (Coord n) (Coord n) ℝ

variable {n : ℕ} (G : Set (Mat n))

def core : Set (Mat n) := closure (pathComponentIn G 1)

def fixing : Set (Mat n) := {A ∈ G | A *ᵥ pole n = pole n}

/-- In three dimensions transitivity suffices directly. In higher
dimensions keep the weight data for the same measured matrix group. -/
def Weights : Prop :=
  (n = 2 ∧ G = Matrix.specialOrthogonalGroup (Coord n) ℝ) ∨
  4 ≤ n ∧ ∃ (k : ℕ) (W R : Set (EuclideanSpace ℝ (Fin k))), Nonempty (Spectrum G W R) ∧
    (Hexagon W → ∀ e : n = 6, Presentation (e ▸ G))

def Groups : Prop :=
  G = Matrix.specialOrthogonalGroup (Coord n) ℝ ∨
    ∃ e : n = 6, ∃ O : Mat 6, Oᵀ * O = 1 ∧ (e ▸ G) = (fun g => O * g * Oᵀ) '' stabilizer

/-- Equalities describe both the available turns and the exclusion of
any others within the connected group. The frame fixes the pole. -/
def Poles : Prop :=
  fixing G = aboutPole '' (Matrix.specialOrthogonalGroup (Fin n) ℝ :
    Set (Matrix (Fin n) (Fin n) ℝ)) ∨
  ∃ e : n = 6, ∃ P : Mat 6, Pᵀ * P = 1 ∧ P *ᵥ pole 6 = pole 6 ∧
    fixing (e ▸ G) = (fun U => P * G2Form.extend U * Pᵀ) ''
      (Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ))

theorem reduce (group : BitGroup G) (even : Even n) : Weights (core G) := by
  have h : TransitiveRotations (core G) := group.core.1
  by_cases big : 4 ≤ n
  · exact .inr ⟨big,SphereRecovery.weight_reduction n even big _ h⟩
  have low := two_le_of_bitGroup group
  have eq : n = 2 := by
    obtain ⟨k,hk⟩ := even
    omega
  subst n
  exact .inl ⟨rfl,SphereThree.transitive_iff.mp h⟩

theorem classify (h : TransitiveRotations G) (even : Even n)
    (weights : Weights G) : Groups G := by
  rcases weights with ⟨_,eq⟩ | ⟨_,_,_,_,⟨s⟩,present⟩
  · exact .inl eq
  rcases full_or_six h even s with eq | ⟨e,hex⟩
  · exact .inl eq
  obtain ⟨hg,hne⟩ := Exceptional.exceptional_example
  exact .inr ⟨e,conjugate (present hex e) (seven SphereRecovery.weight_reduction hg hne)⟩

/-- Move the distinguished vector of the three-form to the actual pole.
Conjugating by a member of the group leaves the group itself unchanged. -/
theorem align {G : Set (Mat 6)} (h : TransitiveRotations G)
    (O : Mat 6) (ho : Oᵀ * O = 1) (eq : G = (fun g => O * g * Oᵀ) '' stabilizer) :
    ∃ P : Mat 6, Pᵀ * P = 1 ∧ P *ᵥ pole 6 = pole 6 ∧
      G = (fun g => P * g * Pᵀ) '' stabilizer := by
  have hv : (O *ᵥ pole 6) ⬝ᵥ (O *ᵥ pole 6) = 1 := by
    rw [orthogonal_dotProduct ho, pole_dotProduct_pole]
  obtain ⟨B,hB,hp⟩ := h.transitive _ _ hv pole_dotProduct_pole
  rw [Matrix.mulVec_mulVec] at hp
  have hb := rotation_transpose_mul (h.rotations hB)
  have he : (B * O)ᵀ * (B * O) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hb, Matrix.one_mul, ho]
  refine ⟨B * O,he,hp,Subset.antisymm ?_ ?_⟩
  · intro A hA
    obtain ⟨X,hX,hxa⟩ := eq.subset (h.mul_mem _ (h.mul_mem _ (h.transpose_mem _ hB) _ hA) _ hB)
    refine ⟨X,hX,?_⟩
    change O * X * Oᵀ = Bᵀ * A * B at hxa
    have bh := mul_eq_one_comm.mp hb
    calc
      _ = B * (O * X * Oᵀ) * Bᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A := by rw [hxa, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bh, Matrix.one_mul,
        Matrix.mul_assoc, bh, Matrix.mul_one]
  · rintro _ ⟨X,hX,rfl⟩
    have hx : O * X * Oᵀ ∈ G := eq.symm.subset ⟨X,hX,rfl⟩
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using
      h.mul_mem _ (h.mul_mem _ hB _ hx) _ (h.transpose_mem _ hB)

theorem poles (h : TransitiveRotations G) (groups : Groups G) : Poles G := by
  rcases groups with eq | ⟨e,O,ho,eq⟩
  · left
    ext A
    constructor
    · rintro ⟨ha,hp⟩
      obtain ⟨R,hr,er⟩ := eq_aboutPole_of_mulVec_pole (eq.subset ha) hp
      exact ⟨R,hr,er.symm⟩
    · rintro ⟨R,hr,rfl⟩
      exact ⟨eq.symm.subset (aboutPole_mem_rotations hr),aboutPole_mulVec_pole _⟩
  · subst n
    obtain ⟨P,hP,hp,ep⟩ := align h O ho eq
    have pt : Pᵀ *ᵥ pole 6 = pole 6 := by
      conv_lhs => rw [← hp]
      rw [Matrix.mulVec_mulVec,hP,Matrix.one_mulVec]
    right
    refine ⟨rfl,P,hP,hp,?_⟩
    change fixing G = _
    rw [ep]
    ext A
    constructor
    · rintro ⟨⟨X,hX,rfl⟩,ha⟩
      have fix : X *ᵥ pole 6 = pole 6 := by
        change (P * X * Pᵀ) *ᵥ pole 6 = pole 6 at ha
        rw [← Matrix.mulVec_mulVec,pt,← Matrix.mulVec_mulVec] at ha
        have e := congrArg (Pᵀ *ᵥ ·) ha
        rwa [Matrix.mulVec_mulVec,hP,Matrix.one_mulVec,pt] at e
      obtain ⟨U,hU,rfl⟩ := Exceptional.stabilizer_at_pole.subset ⟨hX,fix⟩
      exact ⟨U,hU,rfl⟩
    · rintro ⟨U,hU,rfl⟩
      have hu : G2Form.extend U ∈ {X ∈ stabilizer | X *ᵥ pole 6 = pole 6} :=
        Exceptional.stabilizer_at_pole.symm.subset ⟨U,hU,rfl⟩
      refine ⟨⟨_,hu.1,rfl⟩,?_⟩
      change (P * G2Form.extend U * Pᵀ) *ᵥ pole 6 = pole 6
      rw [← Matrix.mulVec_mulVec,pt,← Matrix.mulVec_mulVec,hu.2,hp]

/-- In the same coordinates, a pair whose shared face is a bit and
which allows independent pole turns cannot have a larger ball. -/
def PairBound : Prop :=
  ∀ S : Set (Pair n), Turns.Nonneg S →
    Module.finrank ℝ (vectorSpan ℝ (sharedBit S)) = n + 1 →
    (∀ A ∈ fixing G, ∀ B ∈ fixing G, ∀ ω ∈ S, localPair A B ω ∈ S) → n + 1 ≤ 3

theorem bound (h : Poles G) : PairBound G := by
  intro S pos dim allowed
  rcases h with full | ⟨e,P,hP,hp,eq⟩
  · refine interacting_bits_force_three_dimensions S pos ?_ dim
    intro R hR T hT ω hω
    rw [turn_eq_localPair]
    exact allowed _ (full.symm.subset ⟨R,hR,rfl⟩) _ (full.symm.subset ⟨T,hT,rfl⟩) ω hω
  · subst n
    obtain ⟨Q,hQ,rfl⟩ := pole_frame hP hp
    have turns (V) (hv : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        aboutPole (framedTurn idx Q V) ∈ fixing G := by
      obtain ⟨hu,real⟩ := Spread.realify_blockTurn hv
      apply eq.symm.subset
      refine ⟨V.map (algebraMap ℝ ℂ),hu,?_⟩
      change aboutPole Q * G2Form.extend (V.map (algebraMap ℝ ℂ)) * (aboutPole Q)ᵀ =
        aboutPole (framedTurn idx Q V)
      rw [aboutPole_transpose,G2Form.extend,real,framedTurn,aboutPole,aboutPole,aboutPole,
        Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
      simp [aboutPole]
    have impossible := blocks_bound (by decide) pos dim (by decide) idx hQ
      fun U hU V hV ω hω => by
        rw [turn_eq_localPair]
        exact allowed _ (turns U hU) _ (turns V hV) ω hω
    omega

section Device

open ObservableControls BitCoords
variable {F : ℕ → System.{0}} (m : Measurements.{0} F) {D : Type} [Group D]
    (ρ : D →* (m.Space →L[ℝ] m.Space))

/-- A common chart for the preparations, the chosen pure state and all
the actual devices. The coordinate count includes one weight. -/
structure Chart (a : m.Space) (K : m.Space ≃ᵃ[ℝ] (Coord n → ℝ)) : Prop where
  dim : Module.finrank ℝ m.Space = n + 1
  count : StateCount.K F 2 = n + 2
  even : Even n
  lower : 2 ≤ n
  ball : K '' m.reduction.states = TwoBits.unitBall n
  atPole : K a = pole n
  change : ∀ g v, K (ρ g v) = coordMatrix ρ K g *ᵥ K v
  group : BitGroup (range (coordMatrix ρ K))

/-- Only the image of the devices needs a compact topology. Returning
from that image to device names preserves every coordinate matrix. -/
theorem chart (closed : A10.actual m ρ) (motion : A11 ρ m.reduction.states (fun _ => ()))
    (mix : A1 (observed m.D 2)) (complete : A12 (observed m.D 2))
    (records : JointOutcomes.Available m.D) (rem : TestExtension.Subspaces (observed m.D))
    {a : m.Space} (ha : a ∈ m.reduction.states.extremePoints ℝ) :
    ∃ (k : ℕ) (K : m.Space ≃ᵃ[ℝ] (Coord k → ℝ)), Chart m ρ a K := by
  have stable := FiniteControls.stable m ρ closed
  let inv := ObservableReconstruction.invariant ρ stable
  let σ := ObservableControls.action ρ inv
  let _ := ObservableControls.compact ρ inv m.finite_shape closed.1
  let _ := ObservableControls.topological_group ρ inv m.finite_shape
  have hs (g) : σ g '' m.reduction.states ⊆ m.reduction.states := by
    obtain ⟨u,hu⟩ := (same_actions ρ inv).subset (mem_range_self g)
    change ρ u = σ g at hu
    rw [← hu]
    exact stable u
  let faces := CompleteReadouts.faces m.D rem (m.bit complete)
    (JointOutcomes.append m.D records _)
  obtain ⟨k,K,c,dim,count,h₀,fixed,ball,hp,group⟩ :=
    exists_coord_chart σ (fun v => (continuous_action ρ inv).clm_apply continuous_const)
      _ m.compact_span (m.convex_span mix) m.finite_shape.2 hs
      (ObservableControls.reconstruction ρ inv (fun _ => ()) motion).2
      (BinaryDiscrimination.sure_yes m.D m.reduction.chart complete m.calibrated rem)
      F (tables m.L) faces m.reduction.chart ha
  let matrixOf := fun f : m.Space →L[ℝ] m.Space =>
    LinearMap.toMatrix' (K.linear.toLinearMap ∘ₗ f.toLinearMap ∘ₗ K.linear.symm.toLinearMap)
  have image : range (coordMatrix σ K) = range (coordMatrix ρ K) := by
    change range (matrixOf ∘ σ) = range (matrixOf ∘ ρ)
    rw [range_comp,range_comp,same_actions ρ inv]
  rw [image] at group
  have center (g : D) : ρ g c = c := by
    obtain ⟨u,hu⟩ := (same_actions ρ inv).symm.subset (mem_range_self g)
    rw [← hu]
    exact fixed u
  have even := (Spread.even_of_bit_count (StateCount.K F)
    (count_multiplies F (tables m.L)) (count_increases F faces) (n := k) count).1
  have low := two_le_of_bitGroup group
  refine ⟨k,K,dim,count,even,?_,ball,hp,coordMatrix_mulVec ρ K h₀ center,group⟩
  obtain ⟨r,hr⟩ := even
  omega

end Device

variable {F : ℕ → System.{0}} (O : Family F)

/-- We can choose any measured pure preparation as the pole. Each
matrix in the connected group is realized by an available device. -/
def Measured (property : ∀ {k : ℕ}, Set (Mat k) → Prop) : Prop :=
  ∃ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
    observed m.D = O ∧ A10.actual m ρ ∧ (m.reduction.states.extremePoints ℝ).Nonempty ∧
    ∀ a ∈ m.reduction.states.extremePoints ℝ,
      ∃ (k : ℕ) (K : m.Space ≃ᵃ[ℝ] (Coord k → ℝ)), Chart m ρ a K ∧
        let B := range (BitCoords.coordMatrix ρ K)
        core B ⊆ B ∧ property (core B)

theorem Measured.next {P Q : ∀ {k : ℕ}, Set (Mat k) → Prop} (h : Measured O P)
    (step : ∀ {k} (A : Set (Mat k)), TransitiveRotations A → Even k → P A → Q A) :
    Measured O Q := by
  obtain ⟨m,ρ,ho,actual,ne,charts⟩ := h
  refine ⟨m,ρ,ho,actual,ne,fun a ha => ?_⟩
  obtain ⟨k,K,hk,sub,hp⟩ := charts a ha
  exact ⟨k,K,hk,sub,step _ hk.group.core.1 hk.even hp⟩

end ObservedTurns

namespace FiniteData
open ObservedTurns
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
    (a1 : A1.weighted O d) (a4 : A4.marginals O d)
    (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
    {n : ℕ} (p : Fin n → (O 2).effects) (distinct : A7.distinct O)
    (a7 : A7 (comparison O d a1 a4 a5 a6 a9) p)
    (a8 : A8 (comparison O d a1 a4 a5 a6 a9) p)
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A6 (O (k*2)) (JointOutcomes.table (labs O d a1 a4 a5 a6 a9) hk (by decide) e f))
    (a10 : A10.centered O (reference O d a1 a4 a5 a6 a9 p distinct a7 a8))
    (bitMotion : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      observed m.D = O → A10.actual m ρ → A11 ρ m.reduction.states (fun _ => ()))
    (a12 : A12 (O 2)) (omissions : TestExtension.Subspaces O)

include cells a10 bitMotion a12 omissions

/-- The one-bit laboratory supplies the odd dimension, the transitive
rotation group and, in the higher-dimensional case, its weight system. -/
theorem bit_weights : Measured O Weights := by
  obtain ⟨c,ρ,closed⟩ := a10
  let m : Measurements F := ⟨reference O d a1 a4 a5 a6 a9 p distinct a7 a8,c⟩
  have orig : observed m.D = O := same O d a1 a4 a5 a6 a9
  have records : JointOutcomes.Available m.D := by
    intro k hk
    refine ⟨units O d a1 a4 a5 a6 a9 hk (by decide),?_⟩
    intro e he f hf
    change A6 (observed m.D (k*2)) (JointOutcomes.table (labs O d a1 a4 a5 a6 a9) hk (by decide) e f)
    rw [orig]
    exact cells k hk e he f hf
  have ne := m.finite_shape.2.mono interior_subset
  refine ⟨m,ρ,orig,closed,m.compact_span.extremePoints_nonempty ne,fun a ha => ?_⟩
  obtain ⟨k,K,hk⟩ := chart m ρ closed (bitMotion m ρ orig closed)
    (by rw [orig]; exact mixture O d 2 a1) (by rw [orig]; exact a12)
    records (by rw [orig]; exact omissions) ha
  exact ⟨k,K,hk,hk.group.core.2,reduce _ hk.group hk.even⟩

/-- The classification applies to the actual image of the devices. -/
theorem sphere_groups : Measured O Groups :=
  Measured.next O (bit_weights O d a1 a4 a5 a6 a9 p distinct a7 a8 cells a10 bitMotion a12 omissions)
    fun A h even weights => classify A h even weights

/-- The exact pole stabilizer in the connected rotation group. No
three-dimensional conclusion or reconstruction theorem is an input. -/
theorem pole_stabilizers : Measured O Poles :=
  Measured.next O (sphere_groups O d a1 a4 a5 a6 a9 p distinct a7 a8 cells a10 bitMotion a12 omissions)
    fun A h _ groups => poles A h groups

/-- Apply the pair constraint to the pole turns of this laboratory.
No pair experiment is used to obtain the stabilizer itself. -/
theorem measured_pair_bound : Measured O PairBound :=
  Measured.next O (pole_stabilizers O d a1 a4 a5 a6 a9 p distinct a7 a8 cells a10 bitMotion a12 omissions)
    fun A _ _ h => bound A h

end FiniteData
end
end FromAxioms
