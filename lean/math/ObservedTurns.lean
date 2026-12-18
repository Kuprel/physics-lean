import math.FiniteLaboratories
import math.FiniteRecords
import math.OperationalOdds
import math.SectorContinuity

/-!
# Pole stabilizers of the measured one-bit controls

Use the image of the available devices. Counting gives odd dimension
before any two-bit interaction bound is used. Work in the closure of
the path component of the identity, since additional components can
contain reflections. Identify the entire subgroup fixing a chosen pole.
-/

namespace Theory
noncomputable section
open Set Matrix ThreeDimensions Turns G2Form SphereWeights SphereFrame
  StateCount Laboratory Reconstruction QuantumTheory ManyTables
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
end ObservedTurns
end
end Theory
