import FromAxioms.SphereHexagon
import FromAxioms.CountedTurns

/-!
# Recovering the real group and proving the higher sphere classification
-/

namespace FromAxioms.SphereRecovery
open Matrix Set ThreeDimensions Turns SphereCartan SphereCartan.Torus
open G2Form SphereWeights SphereFrame NormedSpace
open scoped ComplexConjugate Matrix.Norms.Operator
noncomputable section

local notation "M" => Matrix (Coord 6) (Coord 6) ℝ
local notation "C" => Matrix (Coord 6) (Coord 6) ℂ
local notation "V" => Coord 6 → ℝ
local notation "J" => Matrix (Fin 7) (Fin 7) ℂ

variable {r : ℕ} {G : Set (Matrix (Coord 6) (Coord 6) ℝ)} {h : TransitiveRotations G}
  {T : Torus h r} (D : Triangle T) (F : Frame T)

theorem coord_dot (x y : V) :
    star (coordinates x) ⬝ᵥ coordinates y = (↑(x ⬝ᵥ y) : ℂ) := by
  let s := star (z x) ⬝ᵥ z y
  have hh : (↑(x ⬝ᵥ y) : ℂ) = (s + conj s)/2 + ↑(t x) * ↑(t y) := by
    rw [Complex.add_conj,← z_inner x y]
    push_cast
    unfold s
    ring
  rw [hh]
  have hs : (↑(√(2 : ℝ)) : ℂ) * ↑(√(2 : ℝ)) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [coordinates,s,dotProduct,Fin.sum_univ_seven,Fin.sum_univ_three,div_mul_div_comm,hs]
  ring

/-- Change from the real coordinates of the three-form to the pole and
the three pairs of conjugate complex coordinates. -/
def Q : Matrix (Fin 7) (Coord 6) ℂ :=
  Matrix.of fun i j => coordinates (Pi.single j 1) i

theorem Q_read (v : V) : Qᴴ *ᵥ coordinates v = cv v := by
  funext i
  change star (coordinates (Pi.single i 1)) ⬝ᵥ coordinates v = _
  rw [coord_dot]
  simp [cv]

theorem Q_unit : Qᴴ * Q = 1 := by
  ext i j
  change star (coordinates (Pi.single i 1)) ⬝ᵥ coordinates (Pi.single j 1) = _
  rw [coord_dot]
  simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  split <;> simp

theorem Q_full : Q * Qᴴ = 1 :=
  (mul_eq_one_comm_of_card_eq _ _ _ (by simp [Coord])).mp Q_unit

theorem Q_write (v : V) : Q *ᵥ cv v = coordinates v := by
  rw [← Q_read,Matrix.mulVec_mulVec,Q_full,Matrix.one_mulVec]

theorem basis_real (v : V) (i : Coord 6) :
    conj ((D.basis F *ᵥ coordinates v) i) = (D.basis F *ᵥ coordinates v) i := by
  have h0 : D.basis F i 0 = ↑(F.u i) := congrFun (D.base0 F) i
  have he (j) : D.basis F i (q j) = conj (D.basis F i (p j)) := by
    change (D.basis F).col (q j) i = conj ((D.basis F).col (p j) i)
    rw [D.baseP,D.baseQ]
    rfl
  have h1 : D.basis F i 4 = conj (D.basis F i 1) := he 0
  have h2 : D.basis F i 5 = conj (D.basis F i 2) := he 1
  have h3 : D.basis F i 6 = conj (D.basis F i 3) := he 2
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_seven,coordinates,h0,h1,h2,h3]
  ring

def O : M := ((D.basis F) * Q).map Complex.re

theorem lift_O : lift (O D F) = D.basis F * Q := by
  ext i j
  change (((D.basis F * Q) i j).re : ℂ) = _
  exact Complex.conj_eq_iff_re.mp (basis_real D F (Pi.single j 1) i)

theorem orthogonal : (O D F)ᵀ * O D F = 1 := by
  have he : lift ((O D F)ᵀ * O D F) = 1 := by
    rw [lift_mul,← lift_adj,lift_O,conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (D.basis F)ᴴ,D.unitary,Matrix.one_mul,Q_unit]
  ext i j
  apply Complex.ofReal_injective
  change lift _ i j = _
  rw [he]
  simp [Matrix.one_apply]
  split <;> simp

theorem rep_iff (A : M) (B : J) : represents A B ↔ Q * lift A * Qᴴ = B := by
  have he : represents A B ↔ Q * lift A = B * Q := by
    constructor
    · intro hr
      have hv (v : V) : (Q * lift A) *ᵥ cv v = (B * Q) *ᵥ cv v := by
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,lift_mulVec,Q_write,Q_write,hr]
      ext i j
      have hh := hv (Pi.single j 1)
      rw [show cv (Pi.single j 1) = Pi.single j 1 by
        funext k; simp [cv,Pi.single_apply]; split <;> simp,
        Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hh
      exact congrFun hh i
    · intro he v
      rw [← Q_write,← Q_write,← lift_mulVec,Matrix.mulVec_mulVec,he,Matrix.mulVec_mulVec]
  rw [he]
  constructor
  · intro he
    rw [he,Matrix.mul_assoc,Q_full,Matrix.mul_one]
  · intro he
    rw [← he,Matrix.mul_assoc _ Qᴴ,Q_unit,Matrix.mul_one]

theorem encode_O (A : M) :
    D.encode F (lift (O D F * A * (O D F)ᵀ)) = Q * lift A * Qᴴ := by
  rw [lift_mul,lift_mul,← lift_adj,lift_O,conjTranspose_mul]
  change (D.basis F)ᴴ * (D.basis F * Q * lift A * (Qᴴ * (D.basis F)ᴴ)) * D.basis F = _
  simp only [Matrix.mul_assoc,D.unitary,Matrix.mul_one]
  rw [← Matrix.mul_assoc,D.unitary,Matrix.one_mul]

theorem algebra_iff (A : M) :
    (∃ B ∈ envelope (D.coeff F), represents A B) ↔
      O D F * A * (O D F)ᵀ ∈ SphereLie.algebra h := by
  simp only [rep_iff,← encode_O D F,D.envelope_eq F rfl]
  rw [← mem_lift h]
  constructor
  · rintro ⟨_,hm,rfl⟩; exact (D.injective F rfl).mem_set_image.mp hm
  · intro hm; exact ⟨_,(D.injective F rfl).mem_set_image.mpr hm,rfl⟩

def rotate (A B : M) (hab : A * B = 1) : M →* M where
  toFun X := A * X * B
  map_one' := by rw [Matrix.mul_one,hab]
  map_mul' := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B A, mul_eq_one_comm.mp hab,Matrix.one_mul]

theorem rotate_exp (A B : M) (hab : A * B = 1) (X : M) :
    A * exp X * B = exp (A * X * B) := by
  have hv := Matrix.exp_conj A X (isUnit_iff_exists_inv.mpr ⟨B,hab⟩)
  rw [inv_eq_right_inv hab] at hv
  exact hv.symm

/-- Conjugate the generators in each direction. The original group and
the one in the presentation are both generated by their exponentials. -/
theorem recover :
    G = rotated (O D F) (SphereFrame.generated (D.coeff F)) := by
  let A := O D F
  have ha : Aᵀ * A = 1 := orthogonal D F
  have hb := mul_eq_one_comm.mp ha
  have hinv (X : M) : A * (Aᵀ * X * A) * Aᵀ = X := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hb,Matrix.one_mul,Matrix.mul_assoc,hb,
      Matrix.mul_one]
  apply Set.Subset.antisymm
  · intro g hg
    refine ⟨Aᵀ * g * A,?_,hinv g⟩
    intro S hs
    apply SphereLie.generated h (S.comap (rotate _ _ ha)) _ _ hg
    intro X hx
    change Aᵀ * exp X * A ∈ S
    rw [rotate_exp _ _ ha]
    apply hs
    rw [algebra_iff]
    change A * (Aᵀ * X * A) * Aᵀ ∈ SphereLie.algebra h
    rwa [hinv]
  · rintro _ ⟨g,hg,rfl⟩
    let H : Submonoid M :=
      { carrier := G
        one_mem' := h.one_mem
        mul_mem' := fun hx hy => h.mul_mem _ hx _ hy }
    apply hg (H.comap (rotate _ _ hb))
    intro X hx
    change A * exp X * Aᵀ ∈ G
    rw [rotate_exp _ _ hb]
    have hv := (algebra_iff D F X).mp hx
    simpa using hv (1 : ℝ)

include F in
theorem presentation (hh : Hexagon T.W) : Presentation G := by
  obtain ⟨D⟩ := triangle hh
  obtain ⟨B,hb⟩ := D.phase F
  exact ⟨D.coeff B,⟨D.diagonal B rfl,D.cyclic_comm B rfl,hb⟩,O D B,
    orthogonal D B,recover D B⟩

/-- Every group in the classification has the required spectrum. In the
hexagon case the representation determines its real orthogonal conjugacy class. -/
theorem weight_reduction : WeightReduction := by
  intro n hn _ G hg
  obtain ⟨r,⟨T⟩⟩ := exists_torus hg
  obtain ⟨U⟩ := T.pole hn
  obtain ⟨F⟩ := frame U
  refine ⟨r,T.W,T.R,F.spectrum,?_⟩
  intro hh he
  subst n
  exact presentation F hh

/-- A closed connected transitive rotation group in odd ambient dimension
at least five is SO(d), or in dimension seven an orthogonal conjugate of G₂. -/
theorem higher_sphere_classification : HigherSphereClassification :=
  SphereFrame.classification weight_reduction

theorem turns_from_transitivity : TurnsFromTransitivity :=
  G2Form.turnsFromTransitivity_of_classification higher_sphere_classification

theorem nonaxial_cases : SphereCases.NonaxialCases :=
  SphereCases.classification_iff.mp higher_sphere_classification

theorem counted_blocks : CountedTurns.BlockInput :=
  CountedTurns.blocks_of_turns turns_from_transitivity

theorem spread {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) : Spread.PoleTurnsSpreadAt n hn :=
  Spread.spreadAt_of_turnsFromTransitivity turns_from_transitivity hn h4

end
end FromAxioms.SphereRecovery

namespace FromAxioms.SphereRecovery
open Set Matrix ThreeDimensions Turns TwoBits QubitFromModel PairFromModel

/-! ## The pole turns in the dimension and pair arguments -/

/-- The classification supplies the pole turns used by the shared-bit bound. -/
theorem shared_bit_bound {n : ℕ} (𝒮 : Set (Pair n))
    (𝒢 : Set (Matrix (Coord n) (Coord n) ℝ)) (hG : BitGroup 𝒢)
    (hloc : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A *ᵥ pole n = pole n → B *ᵥ pole n = pole n →
      ∀ ω ∈ 𝒮, localPair A B ω ∈ 𝒮)
    (hP : Nonneg 𝒮) (hSubspace : Module.finrank ℝ (vectorSpan ℝ (sharedBit 𝒮)) = n + 1)
    (hn : Even n) : n + 1 ≤ 3 :=
  link_needs_three_of_transitive turns_from_transitivity 𝒮 𝒢 hG hloc hP hSubspace hn

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  {F : ℕ → StateCount.System} (M : Model ρ S F H)

include M in
/-- The bit in the counted model has three real dimensions. -/
theorem bit_dimension : Module.finrank ℝ V = 3 := by
  obtain ⟨_,_,hc⟩ := model_meets_pair_hypotheses M
  exact hc.dim.trans (hc.three turns_from_transitivity)

/-- The pair theorem now needs only the model, face extension and reachability.
The possible reflection of the second bit is kept explicit. -/
theorem pair_states
    (he : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (ht : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Reaches (M.states K) (M.changes K)) :
    ∃ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K ∧ (M.states K = qubitPairs ∨
      localPair 1 (aboutPole !![1, 0; 0, -1]) '' M.states K = qubitPairs) :=
  pair_is_two_qubits_of_model M (fun _ => spread) he ht

end FromAxioms.SphereRecovery
