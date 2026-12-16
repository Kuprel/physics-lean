import FromAxioms.QuantumCone
import FromAxioms.SharedBall
import FromAxioms.Turns

/-!
# The original bit in the coordinates used for pairs

`exists_coord_chart` gets the number of coordinates from the weighted preparations.
It places a chosen pure state at the pole. The matrices in `Turns.BitGroup` are the
images of the original changes of the bit. The path assumption is the continuous
reading of pure-state reachability used in `AffineBit.SmoothlyTransitive` (Hardy, Axiom 5).

`ruleOf` identifies all coordinate rules with affine functionals on the original
space. This includes rules outside the measurement bounds, as needed for linear
combinations of product tests. No pair state set is assumed here.
-/

namespace FromAxioms.BitCoords

open Metric Set Matrix ThreeDimensions SharedBall TwoBits
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An affine chart sends a pure state to a pure state. -/
private theorem pure_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : V ≃ᵃ[ℝ] E) {S : Set V} {a : V} (ha : a ∈ S.extremePoints ℝ) :
    T a ∈ (T '' S).extremePoints ℝ := by
  refine ⟨mem_image_of_mem _ ha.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  change T.toAffineMap a ∈ openSegment ℝ (T.toAffineMap x) (T.toAffineMap y) at h
  rw [← image_openSegment] at h
  obtain ⟨z, hz, he⟩ := h
  obtain rfl := T.injective he
  exact congrArg T (ha.2 hx hy hz)

/-- Relisting two vectors preserves their inner product. -/
theorem ballCoords_inner (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    ballCoords n x ⬝ᵥ ballCoords n y = ⟪x, y⟫ := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, ballCoords, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    star_trivial]
  exact Equiv.sum_comp (coordEquiv n) (fun j => x.ofLp j * y.ofLp j)

private theorem unit_norm {x : Coord n → ℝ} (hx : x ⬝ᵥ x = 1) :
    ‖(ballCoords n).symm x‖ = 1 := by
  have h := ballCoords_dotProduct ((ballCoords n).symm x)
  rw [LinearEquiv.apply_symm_apply, hx] at h
  nlinarith [norm_nonneg ((ballCoords n).symm x)]

/-- The same chart with Euclidean coordinates, for use with theorems about balls. -/
def euclidean (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) :=
  K.trans (ballCoords n).symm.toAffineEquiv

theorem euclidean_ball (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) {S : Set V}
    (hK : K '' S = unitBall n) : euclidean K '' S = closedBall 0 1 := by
  change ((ballCoords n).symm ∘ K) '' S = _
  rw [image_comp, hK, ← ballCoords_closedBall, ← image_comp]
  simp

theorem pure_of_unit (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) {S : Set V}
    (hK : K '' S = unitBall n) {x : Coord n → ℝ} (hx : x ⬝ᵥ x = 1) :
    K.symm x ∈ S.extremePoints ℝ := by
  have h : (ballCoords n).symm x ∈ (closedBall 0 1).extremePoints ℝ := by
    rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm]
    exact unit_norm hx
  have he := pure_image (euclidean K).symm h
  rw [← euclidean_ball K hK, ← image_comp] at he
  change K.symm (ballCoords n ((ballCoords n).symm x)) ∈ _ at he
  simpa [Function.comp_def] using he

section Rules

/-- Pull coordinate rules back through the chart, including their constant term. -/
def ruleOf (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) : Rule n ≃ₗ[ℝ] (V →ᵃ[ℝ] ℝ) :=
  ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (dotProductEquiv ℝ (Coord n))).trans
    (AffineMap.toConstProdLinearMap ℝ).symm).trans (K.congrLeftₗ ℝ ℝ).symm

theorem ruleOf_apply (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) (e : Rule n) (v : V) :
    ruleOf K e v = TwoBits.eval e (K v) := by
  change e.2 ⬝ᵥ K v + e.1 = e.1 + e.2 ⬝ᵥ K v
  exact add_comm _ _

theorem ruleOf_sure (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) :
    ruleOf K sure = AffineMap.const ℝ V 1 := by
  apply AffineMap.ext
  intro v
  simp [ruleOf_apply, TwoBits.eval, sure]

theorem isMeasurement_iff (K : V ≃ᵃ[ℝ] (Coord n → ℝ)) {S : Set V}
    (hK : K '' S = unitBall n) (e : Rule n) :
    IsMeasurement e ↔ ∀ v ∈ S, 0 ≤ ruleOf K e v ∧ ruleOf K e v ≤ 1 := by
  unfold IsMeasurement
  rw [← hK]
  simp only [forall_mem_image, ruleOf_apply]

/-- Any test separating the chosen state from another state is the pole test. -/
theorem ruleOf_yes_pole [FiniteDimensional ℝ V] (K : V ≃ᵃ[ℝ] (Coord n → ℝ))
    {S : Set V} (hK : K '' S = unitBall n) {a : V} (ha : a ∈ S) (hp : K a = pole n)
    (f : V →ᵃ[ℝ] ℝ) (hf : ∀ v ∈ S, 0 ≤ f v ∧ f v ≤ 1) (hy : f a = 1)
    (hn : ∃ b ∈ S, f b = 0) : ruleOf K (yes (pole n)) = f := by
  obtain ⟨b, hb, hno⟩ := hn
  have hball := euclidean_ball K hK
  have hm := (BitChart.image_eq_closedBall_iff _ _).mp hball
  obtain ⟨α, w, hw, he⟩ := BitChart.measurement_in_chart _ S hball f hf
  rw [he] at hy hno
  apply AffineMap.ext
  intro v
  rw [ruleOf_apply, he, Connections.separating_measurement _ _ _ _ ((hm a).mp ha)
    ((hm b).mp hb) hw hy hno, ← ballCoords_inner, ← hp]
  change TwoBits.eval (yes (K a)) (K v) =
    (1 + ballCoords n ((ballCoords n).symm (K a)) ⬝ᵥ
      ballCoords n ((ballCoords n).symm (K v))) / 2
  simp only [LinearEquiv.apply_symm_apply, TwoBits.eval, yes, smul_dotProduct, smul_eq_mul]
  ring

end Rules

variable {G : Type*} [Group G] (ρ : G →* (V →L[ℝ] V)) (K : V ≃ᵃ[ℝ] (Coord n → ℝ))

/-- Matrix of the original action in the linear part of the chart. -/
def coordMatrix (g : G) : Matrix (Coord n) (Coord n) ℝ :=
  LinearMap.toMatrix' (K.linear.toLinearMap ∘ₗ (ρ g).toLinearMap ∘ₗ K.linear.symm.toLinearMap)

theorem coordMatrix_apply (g : G) (x : Coord n → ℝ) :
    coordMatrix ρ K g *ᵥ x = K.linear (ρ g (K.linear.symm x)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem coordMatrix_mulVec {c : V} (h0 : K c = 0) (hc : ∀ g, ρ g c = c) (g : G) (v : V) :
    K (ρ g v) = coordMatrix ρ K g *ᵥ K v := by
  rw [coordMatrix_apply, ← BitChart.linear_sub_center K h0 v, LinearEquiv.symm_apply_apply,
    map_sub, hc, BitChart.linear_sub_center K h0]

theorem coordMatrix_one : coordMatrix ρ K 1 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [coordMatrix_apply, map_one, one_mulVec]
  exact K.linear.apply_symm_apply _

theorem coordMatrix_mul (g h : G) :
    coordMatrix ρ K (g * h) = coordMatrix ρ K g * coordMatrix ρ K h := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, coordMatrix_apply, coordMatrix_apply, coordMatrix_apply,
    LinearEquiv.symm_apply_apply, map_mul]
  rfl

/-- The invariant dot product in the chart gives an orthogonal matrix. -/
theorem coordMatrix_orthogonal {c : V} (h0 : K c = 0) (hc : ∀ g, ρ g c = c)
    (hd : ∀ g u v, K (ρ g u) ⬝ᵥ K (ρ g v) = K u ⬝ᵥ K v) (g : G) :
    (coordMatrix ρ K g)ᵀ * coordMatrix ρ K g = 1 := by
  ext i j
  have h := hd g (K.symm (Pi.single i 1)) (K.symm (Pi.single j 1))
  rw [coordMatrix_mulVec ρ K h0 hc, coordMatrix_mulVec ρ K h0 hc, K.apply_symm_apply,
    K.apply_symm_apply, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at h
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h

variable [TopologicalSpace G]

/-- Any pair of pure states is related by a change joined to the identity. -/
def PurePaths (S : Set V) : Prop :=
  ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g : G, Joined 1 g ∧ ρ g a = b

theorem PurePaths.transitive {S : Set V} (hp : PurePaths ρ S) :
    ∀ a ∈ S.extremePoints ℝ, ∀ b ∈ S.extremePoints ℝ, ∃ g : G, ρ g a = b := by
  intro a ha b hb
  obtain ⟨g, _, hg⟩ := hp a ha b hb
  exact ⟨g, hg⟩

variable [FiniteDimensional ℝ V]

theorem continuous_coordMatrix (hcont : ∀ v, Continuous fun g => ρ g v) :
    Continuous (coordMatrix ρ K) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply i).comp
    (K.linear.toLinearMap.continuous_of_finiteDimensional.comp
      (hcont (K.linear.symm (Pi.single j 1))))

variable [CompactSpace G]

/-- The image of this very action supplies the closed group and the paths in pure-state reachability. -/
theorem bitGroup_of_paths (hcont : ∀ v, Continuous fun g => ρ g v)
    {S : Set V} (hK : K '' S = unitBall n) {c : V} (h0 : K c = 0) (hc : ∀ g, ρ g c = c)
    (hd : ∀ g u v, K (ρ g u) ⬝ᵥ K (ρ g v) = K u ⬝ᵥ K v) (hp : PurePaths ρ S) :
    Turns.BitGroup (range (coordMatrix ρ K)) := by
  have hM := continuous_coordMatrix ρ K hcont
  have hort := coordMatrix_orthogonal ρ K h0 hc hd
  refine ⟨⟨1, coordMatrix_one ρ K⟩, ?_, ?_, ?_, (isCompact_range hM).isClosed, ?_⟩
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨g * h, coordMatrix_mul ρ K g h⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    have h : coordMatrix ρ K g * coordMatrix ρ K g⁻¹ = 1 := by
      rw [← coordMatrix_mul, mul_inv_cancel, coordMatrix_one]
    exact (left_inv_eq_right_inv (hort g) h).symm
  · rintro _ ⟨g, rfl⟩
    exact hort g
  · intro u v hu hv
    obtain ⟨g, hj, hg⟩ := hp _ (pure_of_unit K hK hu) _ (pure_of_unit K hK hv)
    refine ⟨_, ⟨g, rfl⟩, ?_, ?_⟩
    · have h := (joinedIn_univ.mpr hj).map hM
      rwa [image_univ, coordMatrix_one] at h
    · have h := congrArg K hg
      rwa [coordMatrix_mulVec ρ K h0 hc, K.apply_symm_apply, K.apply_symm_apply] at h

open StateCount

/-- **The bit in pair coordinates.** The chart, the count, the pole and the action
all refer to the same preparations. The number of coordinates is an output. -/
theorem exists_coord_chart [IsTopologicalGroup G] (hcont : ∀ v, Continuous fun g => ρ g v)
    (S : Set V) (hcomp : IsCompact S) (hconv : Convex ℝ S) (hint : (interior S).Nonempty)
    (hS : ∀ g, ρ g '' S ⊆ S) (hp : PurePaths ρ S) (hA : BitAxioms.SureYesIsUnique S)
    (F : ℕ → StateCount.System)
    (h2 : ∀ a b, 1 ≤ a → 1 ≤ b → LocalTables (F a) (F b) (F (a * b)))
    (h3 : ∀ m, 1 ≤ m → ProperFace (F m) (F (m + 1)))
    (C : WeightedChart (F 2) S) {a : V} (ha : a ∈ S.extremePoints ℝ) :
    ∃ (n : ℕ) (T : V ≃ᵃ[ℝ] (Coord n → ℝ)) (c : V),
      Module.finrank ℝ V = n + 1 ∧ StateCount.K F 2 = n + 2 ∧
      T c = 0 ∧ (∀ g, ρ g c = c) ∧ T '' S = unitBall n ∧ T a = pole n ∧
      Turns.BitGroup (range (coordMatrix ρ T)) := by
  obtain ⟨k, hk, hdim, -⟩ := dimension_choices F h2 h3 C hint
  have htwo : 2 ^ 1 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk
  let n := Module.finrank ℝ V - 1
  have hn : Module.finrank ℝ V = n + 1 := by unfold n; omega
  obtain ⟨B, c, r, hr, hsymm, hpos, hinv, hc, he⟩ :=
    BitAxioms.bit_is_a_ball_from_axioms ρ hcont S hcomp hconv hint hS
      (PurePaths.transitive ρ hp) hA
  obtain ⟨T, h0, hB, hball⟩ := BitChart.exists_chart hn B hsymm hpos c hr
  rw [← he] at hball
  have hu := pure_image T ha
  rw [hball, StrictConvexSpace.extremePoints_closedBall_eq_sphere,
    mem_sphere_zero_iff_norm] at hu
  let p := (ballCoords n).symm (pole n)
  have heq : ‖T a‖ = ‖p‖ := hu.trans (unit_norm pole_dotProduct_pole).symm
  let R := Submodule.reflection (ℝ ∙ (T a - p))ᗮ
  have hR : R (T a) = p := Submodule.reflection_sub heq
  let L := T.trans (R.toLinearEquiv.trans (ballCoords n)).toAffineEquiv
  have hL (x) : L x = ballCoords n (R (T x)) := rfl
  have hL0 : L c = 0 := by rw [hL, h0, map_zero, map_zero]
  have hLS : L '' S = unitBall n := by
    change (ballCoords n ∘ R ∘ T) '' S = _
    rw [image_comp, image_comp, hball, R.image_closedBall, map_zero, ballCoords_closedBall]
  refine ⟨n, L, c, hn, by rw [count_bit F C hint, hn], hL0, hc, hLS, ?_, ?_⟩
  · rw [hL, hR]
    exact (ballCoords n).apply_symm_apply _
  · apply bitGroup_of_paths ρ L hcont hLS hL0 hc _ hp
    intro g u v
    obtain ⟨U, hU⟩ := BitChart.symmetry_is_isometry ρ B hinv hc hr.ne' T h0 hB g
    simp only [hL, ballCoords_inner, R.inner_map_map, hU, U.inner_map_map]

/-! ## A concrete instance for the single bit -/

open QuantumCone AffineBit

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Read the three Bloch coordinates as a Euclidean vector. -/
def toEuclidean : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 ![x.1, x.2.1, x.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

theorem mem_blochBall_iff (x : ℝ × ℝ × ℝ) :
    x ∈ blochBall ↔ toEuclidean x ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
  simp [blochBall, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- The weighted chart from the actual cone of positive two-by-two matrices. -/
def blochChart : WeightedChart (quantumSystem 2) (closedBall (0 : E3) 1) := by
  let e := (LinearEquiv.refl ℝ ℝ).prodCongr toEuclidean
  refine ⟨e.toLinearMap ∘ₗ qubitChart.coords, ?_, ?_⟩
  · intro x hx y hy he
    exact qubitChart.faithful hx hy (e.injective he)
  · change (e ∘ qubitChart.coords) '' _ = _
    rw [image_comp, qubitChart.image]
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, x, hx, rfl⟩, rfl⟩
      exact ⟨t, ht, toEuclidean x, (mem_blochBall_iff x).mp hx, map_smul e t _⟩
    · rintro ⟨t, ht, x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := toEuclidean.surjective x
      exact ⟨_, ⟨t, ht, y, (mem_blochBall_iff y).mpr hx, rfl⟩, map_smul e t _⟩

/-- The quantum count and the full symmetry group of the single ball meet B1.
Allowing a mirror on an isolated bit here makes no claim about pair locality. -/
theorem qubit_coord_chart :
    ∃ T : E3 ≃ᵃ[ℝ] (Coord 2 → ℝ), T '' closedBall 0 1 = unitBall 2 ∧
      StateCount.K quantumSystem 2 = 4 ∧
      Turns.BitGroup (range (coordMatrix (linearPart (closedBall 0 1)) T)) := by
  have hd : 2 ≤ Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; decide
  obtain ⟨htop, hcompact, hcont, hs, hconv, hi, hS, -, -, hu⟩ := ball_symmetry_hypotheses hd
  have hp : PurePaths (linearPart (closedBall (0 : E3) 1)) (closedBall 0 1) := by
    intro a ha b hb
    obtain ⟨g, hj, hg⟩ := ball_smoothlyTransitive hd a ha b hb
    exact ⟨g, hj, by rw [ball_linearPart]; exact hg⟩
  have ha : (ballCoords 2).symm (pole 2) ∈ (closedBall 0 1).extremePoints ℝ := by
    rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm]
    exact unit_norm pole_dotProduct_pole
  obtain ⟨n, T, _, hn, hk, -, -, him, -, hG⟩ :=
    exists_coord_chart _ hcont _ hs hconv hi hS hp hu quantumSystem
      (fun a b _ _ => quantumTables a b) (fun m _ => quantumFace m) blochChart ha
  rw [finrank_euclideanSpace_fin] at hn
  have : n = 2 := by omega
  subst n
  exact ⟨T, him, hk, hG⟩

end

end FromAxioms.BitCoords
