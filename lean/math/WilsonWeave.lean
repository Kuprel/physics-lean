import math.WilsonLoom

/-!
# The transports of a loom

The transport by the matrix of a loom, with and without noise, acts on the parts by the transports
of single routes (`Loom.plain_woven`, `Loom.noisy_woven`). For two routes the noise changes the
transport by at most (1 + 2N/b)^k - 1, where k is the number of common links (`Loom.fuzzy_near`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable {N Ω : Type} [Fintype N] [DecidableEq N] [Fintype Ω]

theorem sand_sums (c : ℝ) (A B : Ω → Matrix N N ℂ) (X : Frob N) :
    sand (∑ ω, c • A ω) (∑ ω, c • B ω) X = ∑ ω, ∑ ω', (c*c) • sand (A ω) (B ω') X := by
  simp only [sand_apply,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,star_trivial,
    Finset.sum_mul,Finset.mul_sum,map_sum,Matrix.smul_mul,Matrix.mul_smul,map_smul,smul_smul]
  exact Finset.sum_comm

theorem word_wild {κ : Type} [Fintype κ] (l : List (κ × Bool)) :
    Mild fun m : κ → Matrix N N ℂ => ofMat (word l m) := by
  have h := word_mild l (0 : κ → Matrix N N ℂ)
  simp only [zero_add] at h
  exact h

end

section
variable [Extra] {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Type} [Fintype N] [DecidableEq N]
  {R : Colour G N} {r : ℕ}

omit [IsTopologicalGroup G] in
theorem pair_half {ψ : C(Cell → G,E)} (h : Pair R E ψ) : ψ ∈ Half E := by
  obtain ⟨S,hS,t⟩ := h
  exact ⟨S,fun e he => (hS e he).2.2,t.sees⟩

omit [IsTopologicalGroup G] in
/-- Transports by links of the slices 0 and 1 keep the functions of these slices. -/
theorem pair_trans {Λ : C(Cell → G,E →L[ℝ] E)} {S : Finset Cell}
    (hS : ∀ e ∈ S, e.2 ≠ 0 ∧ (e.1 0 = 0 ∨ e.1 0 = 1) ∧ 0 ≤ e.1 1) (u : Thru R S Λ)
    {ψ : C(Cell → G,E)} (h : Pair R E ψ) : Pair R E (trans Λ r ψ) := by
  classical
  obtain ⟨K,hK,t⟩ := h
  refine ⟨S ∪ K.image (moved (ahead r)),fun e he => ?_,(trans Λ r ψ).continuous,fun x y k => ?_⟩
  · rcases Finset.mem_union.mp he with q | q
    · exact hS e q
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp q
    obtain ⟨a,b,c⟩ := hK i hi
    refine ⟨a,?_,?_⟩
    · change i.1 0 + ahead r 0 = 0 ∨ i.1 0 + ahead r 0 = 1
      rwa [ahead_time,add_zero]
    change 0 ≤ i.1 1 + ahead r 1
    rw [ahead_side]
    omega
  rw [trans_apply,trans_apply,u.fiber x y fun e he => k e (Finset.mem_union_left _ he)]
  exact congrArg _ (t.fiber _ _ fun e he =>
    k (moved (ahead r) e) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))

end

section
variable [Extra] {G Λ Ω N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype Λ] [DecidableEq Λ] [Fintype Ω] {r : ℕ}
  (T : Loom G Λ Ω r) (R : Colour G N) {b : ℝ}

/-- The transport of two single routes. -/
def Loom.clean (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) : C(Cell → G,Frob N →L[ℝ] Frob N) :=
  ⟨fun z => sand (word (T.letters h k ω) (look R T.spot (fold z)))
      (word (T.letters h' k' ω') (look R T.spot z)),
    sand_cont ((word_cont _).comp ((look_cont _).comp fold_cont)) ((word_cont _).comp (look_cont _))⟩

/-- The transport of two single routes with the same noise. -/
def Loom.fuzzy (hb : 0 < b) (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) :
    C(Cell → G,Frob N →L[ℝ] Frob N) :=
  ⟨fun z => smear b (word (T.letters h k ω)) (word (T.letters h' k' ω')) (look R T.spot (fold z))
      (look R T.spot z),by
    have : FirstCountableTopology (Cell → G) :=
      TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
    exact smear_cont hb (word_wild _) (word_wild _) ((look_cont _).comp fold_cont) (look_cont _)⟩

/-- The transport by the matrix of the loom. -/
def Loom.carry : C(Cell → G,Frob (Λ × N) →L[ℝ] Frob (Λ × N)) := plain R T.spot T.block_mild

/-- The transport by the matrix of the loom with noise. -/
def Loom.blur (hb : 0 < b) : C(Cell → G,Frob (Λ × N) →L[ℝ] Frob (Λ × N)) :=
  noisy R T.spot hb T.block_mild

variable (Λ Ω) in
/-- The weight of a pair of routes. -/
def share2 : ℝ := share Λ Ω * share Λ Ω

omit [DecidableEq Λ] in
omit [Extra] in
theorem share2_nonneg : 0 ≤ share2 Λ Ω := mul_nonneg share_nonneg share_nonneg

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.part_block (h k : Λ) (m m' : T.links → Matrix N N ℂ)
    (X : Frob (Λ × N)) : part h k (sand (T.block m) (T.block m') X) =
      ∑ h', ∑ k', ∑ ω, ∑ ω', share2 Λ Ω • sand (word (T.letters h h' ω) m)
        (word (T.letters k k' ω') m') (part h' k' X) := by
  rw [part_sand]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [T.cut_block,T.cut_block,sand_sums]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.plain_woven : Woven r (share2 Λ Ω) (T.clean R) (trans (T.carry R) r) := by
  intro ψ h k
  ext1 z
  rw [piece_apply,trans_apply]
  refine (T.part_block h k _ _ _).trans ?_
  simp only [sum_apply,smul_apply]
  rfl

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.noisy_woven (hb : 0 < b) :
    Woven r (share2 Λ Ω) (T.fuzzy R hb) (trans (T.blur R hb) r) := by
  intro ψ h k
  ext1 z
  rw [piece_apply,trans_apply]
  let u := look R T.spot (fold z)
  let v := look R T.spot z
  let X := ψ (shift (ahead r) z)
  have i := (sand_mild (T.block_mild.shift u) (T.block_mild.shift v)).int hb
  have i' : Integrable (fun x => sand (T.block (u + x)) (T.block (v + x)) X)
      (cloudy T.links (Matrix N N ℂ) b) := i.apply_continuousLinearMap _
  have j (h' k' : Λ) (ω ω' : Ω) : Integrable (fun x => sand (word (T.letters h h' ω) (u + x))
      (word (T.letters k k' ω') (v + x)) (part h' k' X)) (cloudy T.links (Matrix N N ℂ) b) :=
    ((sand_mild ((word_wild _).shift u) ((word_wild _).shift v)).int hb).apply_continuousLinearMap _
  change part h k ((∫ x, sand (T.block (u + x)) (T.block (v + x)) ∂cloudy _ _ b) X) = _
  rw [ContinuousLinearMap.integral_apply i]
  refine ((LinearMap.toContinuousLinearMap (part (N := N) h k)).integral_comp_comm i').symm.trans ?_
  change ∫ x, part h k (sand (T.block (u + x)) (T.block (v + x)) X) ∂cloudy _ _ b = _
  simp only [T.part_block]
  have j0 (h' k' : Λ) (ω ω' : Ω) : Integrable (fun x => share2 Λ Ω •
      sand (word (T.letters h h' ω) (u + x)) (word (T.letters k k' ω') (v + x)) (part h' k' X))
        (cloudy T.links (Matrix N N ℂ) b) := (j h' k' ω ω').smul (share2 Λ Ω)
  have j1 (h' k' : Λ) (ω : Ω) := integrable_finsetSum Finset.univ fun ω' (_ : ω' ∈ Finset.univ) =>
    j0 h' k' ω ω'
  have j2 (h' k' : Λ) := integrable_finsetSum Finset.univ fun ω (_ : ω ∈ Finset.univ) => j1 h' k' ω
  have j3 (h' : Λ) := integrable_finsetSum Finset.univ fun k' (_ : k' ∈ Finset.univ) => j2 h' k'
  rw [integral_finsetSum _ fun h' _ => j3 h']
  simp only [sum_apply,smul_apply]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [integral_finsetSum _ fun k' _ => j2 h' k']
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [integral_finsetSum _ fun ω _ => j1 h' k' ω]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_finsetSum _ fun ω' _ => j0 h' k' ω ω']
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [integral_smul]
  refine congrArg _ ?_
  exact (ContinuousLinearMap.integral_apply
    ((sand_mild ((word_wild _).shift u) ((word_wild _).shift v)).int hb) _).symm

omit [DecidableEq Λ] in
omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.clean_norm (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) (z : Cell → G) :
    ‖T.clean R h k ω h' k' ω' z‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  rw [one_mul]
  have i (z : Cell → G) : Iso (look R T.spot z) := rho_iso R fun e => z (T.spot e)
  have a := iso_mul (i (fold z)) (T.letters h k ω) (toMat X)
  have c := iso_mul' (i z) (back (T.letters h' k' ω'))
    (word (T.letters h k ω) (look R T.spot (fold z)) * toMat X)
  rw [word_back,a] at c
  exact c.le

variable (N b) in
/-- The bound for the effect of the noise on two routes. -/
def Loom.excess (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) : ℝ :=
  (1 + 2*Fintype.card N/b)^(common (T.way h k ω) (T.way h' k' ω')).card - 1

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [DecidableEq N] [Fintype Λ] [DecidableEq Λ]
  [Fintype Ω] in
theorem Loom.excess_nonneg (hb : 0 < b) (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) :
    0 ≤ T.excess N b h k ω h' k' ω' := by
  refine sub_nonneg.mpr (one_le_pow₀ ?_)
  have : 0 ≤ 2*(Fintype.card N : ℝ)/b := by positivity
  linarith only [this]

omit [DecidableEq Λ] in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- **The effect of the noise on two routes.** -/
theorem Loom.fuzzy_near (hb : 0 < b) (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) (z : Cell → G) :
    ‖(T.fuzzy R hb h k ω h' k' ω' - T.clean R h k ω h' k' ω') z‖ ≤ T.excess N b h k ω h' k' ω' := by
  have i (z : Cell → G) : Iso (look R T.spot z) := rho_iso R fun e => z (T.spot e)
  have co : (common (T.way h k ω) (T.way h' k' ω')).card =
      (common (T.letters h k ω) (T.letters h' k' ω')).card := by
    have a := common_val (T.letters h k ω) (T.letters h' k' ω')
    rwa [Loom.letters,Loom.letters,inside_val,inside_val] at a
  refine norm_le_of_pair (T.excess_nonneg hb _ _ _ _ _ _) fun X Y => ?_
  let u := look R T.spot (fold z)
  let v := look R T.spot z
  have q := (sand_mild ((word_wild (T.letters h k ω)).shift u)
    ((word_wild (T.letters h' k' ω')).shift v)).int hb
  have q' : Integrable (fun x => sand (word (T.letters h k ω) (u + x))
      (word (T.letters h' k' ω') (v + x)) X) (cloudy T.links (Matrix N N ℂ) b) :=
    q.apply_continuousLinearMap _
  have m := middle hb (i (fold z)) (i z) (T.letters_nodup h k ω) (T.letters_nodup h' k' ω')
    (toMat X) (toMat Y)
  rw [← co] at m
  refine le_of_eq_of_le (congrArg abs ?_) m
  change ⟪Y,(∫ x, sand (word (T.letters h k ω) (u + x)) (word (T.letters h' k' ω') (v + x))
    ∂cloudy _ _ b) X - sand (word (T.letters h k ω) u) (word (T.letters h' k' ω') v) X⟫_ℝ = _
  rw [inner_sub_right,ContinuousLinearMap.integral_apply q,← integral_inner q']
  rfl

/-! ## Which links are read -/

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] [DecidableEq Λ] in
theorem Loom.look_deck {x y : Cell → G} (h : ∀ e ∈ T.deck, R.ρ (x e) = R.ρ (y e)) :
    look R T.spot x = look R T.spot y ∧ look R T.spot (fold x) = look R T.spot (fold y) :=
  ⟨funext fun e => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))),
    funext fun e => h _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun e => opp (T.spot e)) (Finset.mem_univ e)))⟩

omit [DecidableEq Λ] in
omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.clean_sees (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) :
    Sees T.deck (T.clean R h k ω h' k' ω') := fun x y l => by
  obtain ⟨a,c⟩ := T.look_deck R fun e he => congrArg R.ρ (l e he)
  change sand (word _ (look R T.spot (fold x))) (word _ (look R T.spot x)) = _
  rw [a,c]
  rfl

omit [DecidableEq Λ] in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.fuzzy_sees (hb : 0 < b) (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) :
    Sees T.deck (T.fuzzy R hb h k ω h' k' ω') := fun x y l => by
  obtain ⟨a,c⟩ := T.look_deck R fun e he => congrArg R.ρ (l e he)
  change smear b _ _ (look R T.spot (fold x)) (look R T.spot x) = _
  rw [a,c]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.plain_thru : Thru R T.deck (T.carry R) := ⟨(T.carry R).continuous,fun x y l => by
  obtain ⟨a,c⟩ := T.look_deck R l
  change sand (T.block (look R T.spot (fold x))) (T.block (look R T.spot x)) = _
  rw [a,c]
  rfl⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.noisy_thru (hb : 0 < b) : Thru R T.deck (T.blur R hb) :=
    ⟨(T.blur R hb).continuous,fun x y l => by
  obtain ⟨a,c⟩ := T.look_deck R l
  change smear b _ _ (look R T.spot (fold x)) (look R T.spot x) = _
  rw [a,c]
  rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.plain_ahead : Ahead (T.carry R) := slab_ahead T.deck_slab (T.plain_thru R).sees

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.noisy_ahead (hb : 0 < b) : Ahead (T.blur R hb) :=
  slab_ahead T.deck_slab (T.noisy_thru R hb).sees

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.plain_pair {ψ : C(Cell → G,Frob (Λ × N))} (h : Pair R (Frob (Λ × N)) ψ) :
    Pair R (Frob (Λ × N)) (trans (T.carry R) r ψ) :=
  pair_trans (fun e he => by
    obtain ⟨a,b,c,_⟩ := T.deck_flat e he
    exact ⟨a,b,c⟩) (T.plain_thru R) h

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.noisy_pair (hb : 0 < b) {ψ : C(Cell → G,Frob (Λ × N))}
    (h : Pair R (Frob (Λ × N)) ψ) : Pair R (Frob (Λ × N)) (trans (T.blur R hb) r ψ) :=
  pair_trans (fun e he => by
    obtain ⟨a,b,c,_⟩ := T.deck_flat e he
    exact ⟨a,b,c⟩) (T.noisy_thru R hb) h

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
/-- The transport without noise is symmetric. -/
theorem Loom.plain_faces : Faces r (T.carry R) (T.carry R) := fun z X Y => by
  change ⟪sand (T.block (look R T.spot (fold (reflectAlong 1 (shift (ahead r) z)))))
    (T.block (look R T.spot (reflectAlong 1 (shift (ahead r) z)))) X,Y⟫_ℝ =
      ⟪X,sand (T.block (look R T.spot (fold z))) (T.block (look R T.spot z)) Y⟫_ℝ
  rw [fold_mirror,fold_shift (ahead_time r),T.turned,T.turned,sand_adjoint,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose]

/-- The matrix of the loom in the slice 1. -/
def Loom.sheet (z : Cell → G) : Matrix (Λ × N) (Λ × N) ℂ := T.block (look R T.spot z)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.sheet_late : Late (T.sheet R) :=
  ⟨Finset.univ.image T.spot,fun e he => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨(T.spot_flat i).2.1,(T.spot_flat i).1.ge⟩,fun x y l => congrArg T.block (funext fun e =>
      congrArg R.ρ (l _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))))⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Loom.sheet_cont : Continuous (T.sheet R) :=
  (toMat_cont.comp T.block_mild.1).comp (look_cont _)

end

end
end Theory.WilsonLoom
