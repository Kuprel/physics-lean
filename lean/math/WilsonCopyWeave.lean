import math.WilsonCopyStep

/-!
# Looms for a product of slots

Let S(g) = J₀(ρ(g)) ⋯ J_{m-1}(ρ(g)) with slots J_j (`Cabled`), for example S = ρ⊗ᵐ. A word in the
matrices S(g_e) is a word in the matrices J_j(ρ(g_e)) which is m times as long (`word_long`). The
matrix of a loom for S is a function of m copies of every link which is affine in every copy
(`Loom.copy_lines`), and the copies get independent noise.

On two routes with c common links the noise changes the transport by at most (1 + 2N/b)^(mc) - 1
(`Loom.copy_near`).
-/

set_option autoImplicit false

namespace Theory.WilsonCopies
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonLoom
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## Long words -/

section
variable {κ N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] {m : ℕ}

/-- The product of the slots. -/
def fuse (J : Fin m → Slot N I) (x : κ × Fin m → Matrix N N ℂ) (e : κ) : Matrix I I ℂ :=
  (List.ofFn fun j => J j (x (e,j))).prod

/-- The m letters of one letter. -/
def strand (m : ℕ) (a : κ × Bool) : List ((κ × Fin m) × Bool) :=
  if a.2 then List.ofFn fun j => ((a.1,j),true) else back (List.ofFn fun j => ((a.1,j),true))

/-- The word with m letters for every letter. -/
def long (m : ℕ) : List (κ × Bool) → List ((κ × Fin m) × Bool)
  | [] => []
  | a::l => strand m a ++ long m l

theorem word_true {ι : Type} (L : List ι) (x : ι → Matrix I I ℂ) :
    word (L.map fun i => (i,true)) x = (L.map x).prod := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,word,ih,List.map_cons,List.prod_cons]
    rfl

theorem word_strand (J : Fin m → Slot N I) (x : κ × Fin m → Matrix N N ℂ) (e : κ) (b : Bool) :
    word (strand m (e,b)) (slots (fun p : κ × Fin m => J p.2) x) = orient b (fuse J x e) := by
  have k : word (List.ofFn fun j : Fin m => (((e,j) : κ × Fin m),true))
      (slots (fun p : κ × Fin m => J p.2) x) = fuse J x e := by
    have a : (List.ofFn fun j : Fin m => (((e,j) : κ × Fin m),true)) =
        (List.ofFn fun j : Fin m => ((e,j) : κ × Fin m)).map fun i => (i,true) := by
      rw [List.map_ofFn]
      rfl
    rw [a,word_true,List.map_ofFn]
    rfl
  cases b
  · change word (back _) _ = _
    rw [word_back,k]
    rfl
  exact k

/-- **A word in the products is a long word in the slots.** -/
theorem word_long (J : Fin m → Slot N I) (x : κ × Fin m → Matrix N N ℂ) (l : List (κ × Bool)) :
    word (long m l) (slots (fun p : κ × Fin m => J p.2) x) = word l (fuse J x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨e,b⟩ := a
    rw [long,word_append,word_strand,ih,word]

theorem strand_names (a : κ × Bool) (p : κ × Fin m) :
    p ∈ (strand m a).map Prod.fst ↔ p.1 = a.1 := by
  have k : p ∈ (List.ofFn fun j : Fin m => (((a.1,j) : κ × Fin m),true)).map Prod.fst ↔
      p.1 = a.1 := by
    rw [List.map_ofFn,List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩
      rfl
    exact fun h => ⟨p.2,Prod.ext h.symm rfl⟩
  rw [strand]
  split_ifs
  · exact k
  rw [back_names,List.mem_reverse]
  exact k

theorem strand_nodup (a : κ × Bool) : ((strand m a).map Prod.fst).Nodup := by
  have k : ((List.ofFn fun j : Fin m => (((a.1,j) : κ × Fin m),true)).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr fun i j h => congrArg Prod.snd h
  rw [strand]
  split_ifs
  · exact k
  rw [back_names,List.nodup_reverse]
  exact k

theorem long_names (l : List (κ × Bool)) (p : κ × Fin m) :
    p ∈ (long m l).map Prod.fst ↔ p.1 ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [long]
  | cons a l ih =>
    rw [long,List.map_append,List.mem_append,strand_names,ih,List.map_cons,List.mem_cons]

theorem long_nodup {l : List (κ × Bool)} (h : (l.map Prod.fst).Nodup) :
    ((long m l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [long]
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [long,List.map_append]
    refine List.Nodup.append (strand_nodup a) (ih h.2) fun p hp hq => h.1 ?_
    rw [← (strand_names a p).mp hp]
    exact (long_names l p).mp hq

variable [DecidableEq κ]

theorem common_long (l l' : List (κ × Bool)) :
    (common (long m l) (long m l')).card = m * (common l l').card := by
  have e : common (long m l) (long m l') = common l l' ×ˢ (Finset.univ : Finset (Fin m)) := by
    ext p
    simp only [common,names,Finset.mem_inter,List.mem_toFinset,Finset.mem_product,Finset.mem_univ,
      and_true,long_names]
  rw [e,Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_comm]

variable [Fintype κ]

omit [DecidableEq κ] in
theorem fuse_wild (J : Fin m → Slot N I) (l : List (κ × Bool)) :
    Mild fun x : κ × Fin m → Matrix N N ℂ => word l (fuse J x) := by
  simp only [← word_long]
  exact mild_slots _ (word_wild (long m l))

omit [Fintype κ] in
theorem fuse_lines (J : Fin m → Slot N I) {l : List (κ × Bool)} (h : (l.map Prod.fst).Nodup) :
    Lines fun x : κ × Fin m → Matrix N N ℂ => word l (fuse J x) := by
  intro i x
  obtain ⟨c,L,e⟩ := slots_line (fun p : κ × Fin m => J p.2) (long_nodup (m := m) h) i 0 x
  refine ⟨c,L,fun z => ?_⟩
  have k := e z
  rw [zero_add,word_long] at k
  exact k

end

/-! ## Looms -/

section
variable [Extra] {G Λ Ω N I : Type} [Group G] [Fintype Λ] [DecidableEq Λ] [Fintype Ω] {r : ℕ}
  (T : Loom G Λ Ω r) [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] {m : ℕ}
  (J : Fin m → Slot N I)

/-- The matrix of the loom as a function of the copies. -/
def Loom.copy (x : T.links × Fin m → Matrix N N ℂ) : Matrix (Λ × I) (Λ × I) ℂ := T.block (fuse J x)

theorem Loom.copy_mild :
    Mild fun x : T.links × Fin m → Matrix N N ℂ => ofMat (Loom.copy T J x) := by
  simp only [Loom.copy,T.block_lay]
  refine mild_sum _ fun h => mild_sum _ fun k => mild_sum _ fun ω => ?_
  exact mild_map (LinearMap.toContinuousLinearMap (share Λ Ω • lay (N := I) h k)) (fuse_wild J _)

theorem Loom.copy_lines :
    Lines fun x : T.links × Fin m → Matrix N N ℂ => ofMat (Loom.copy T J x) := by
  simp only [Loom.copy,T.block_lay]
  refine lines_sum _ fun h => lines_sum _ fun k => lines_sum _ fun ω => ?_
  exact lines_map (share Λ Ω • lay (N := I) h k) (fuse_lines J (T.letters_nodup h k ω))

/-- The links of the copies. -/
def Loom.spot_copy (m : ℕ) (p : T.links × Fin m) : Cell := T.spot p.1

omit [DecidableEq Λ] in
theorem Loom.spot_even (m : ℕ) : Evenly m (Loom.spot_copy T m) := even_copies T.spot_injective m

omit [DecidableEq Λ] in
theorem Loom.spot_copy_flat (p : T.links × Fin m) : (Loom.spot_copy T m p).1 0 = 1 ∧
    (Loom.spot_copy T m p).2 ≠ 0 ∧ 0 ≤ (Loom.spot_copy T m p).1 1 ∧
      (Loom.spot_copy T m p).1 1 < r := T.spot_flat p.1

end

section
variable {G N I : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] [Fintype I]
  [DecidableEq I] {m : ℕ}

/-- S(g) is the product of the matrices J_j(ρ(g)). -/
def Cabled (J : Fin m → Slot N I) (R : Colour G N) (S : Colour G I) : Prop :=
  ∀ g, S.ρ g = (List.ofFn fun j => J j (R.ρ g)).prod

/-- The matrices of S are functions of the matrices of ρ. -/
theorem Cabled.fiber {J : Fin m → Slot N I} {R : Colour G N} {S : Colour G I} (c : Cabled J R S)
    {g h : G} (e : R.ρ g = R.ρ h) : S.ρ g = S.ρ h := by rw [c,c,e]

theorem Cabled.iso {J : Fin m → Slot N I} {R : Colour G N} {κ : Type} (y : κ → G) :
    Iso (slots (fun p : κ × Fin m => J p.2) fun p => R.ρ (y p.1)) := fun p b B =>
  rho_iso (hold (J p.2) R) (fun _ : Unit => y p.1) () b B

end

section
variable [Extra] {G Λ Ω N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Fintype Ω]
  {r : ℕ} (T : Loom G Λ Ω r) {m : ℕ} {J : Fin m → Slot N I} {R : Colour G N} {S : Colour G I}
  {b : ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [DecidableEq Λ] in
theorem Loom.fuse_look (c : Cabled J R S) (z : Cell → G) :
    fuse J (look R (Loom.spot_copy T m) z) = look S T.spot z :=
  funext fun e => (c (z (T.spot e))).symm

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem Loom.copy_look (c : Cabled J R S) (z : Cell → G) :
    Loom.copy T J (look R (Loom.spot_copy T m) z) = T.sheet S z := by
  rw [Loom.copy,Loom.fuse_look T c]
  rfl

variable (J R)

/-- The transport of two single routes with the same noise in the copies. -/
def Loom.copy_fuzzy (hb : 0 < b) (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) :
    C(Cell → G,Frob I →L[ℝ] Frob I) :=
  ⟨fun z => smear b (fun x => word (T.letters h k ω) (fuse J x))
      (fun x => word (T.letters h' k' ω') (fuse J x)) (look R (Loom.spot_copy T m) (fold z))
      (look R (Loom.spot_copy T m) z),by
    have : FirstCountableTopology (Cell → G) :=
      TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
    exact smear_cont hb (fuse_wild J _) (fuse_wild J _) ((look_cont _).comp fold_cont) (look_cont _)⟩

/-- The transport by the matrix of the loom with noise in the copies. -/
def Loom.copy_blur (hb : 0 < b) : C(Cell → G,Frob (Λ × I) →L[ℝ] Frob (Λ × I)) :=
  noisy R (Loom.spot_copy T m) hb (Loom.copy_mild T J)

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Loom.copy_woven (hb : 0 < b) :
    Woven r (share2 Λ Ω) (Loom.copy_fuzzy T J R hb) (trans (Loom.copy_blur T J R hb) r) := by
  intro ψ h k
  ext1 z
  rw [piece_apply,trans_apply]
  let u := look R (Loom.spot_copy T m) (fold z)
  let v := look R (Loom.spot_copy T m) z
  let X := ψ (shift (ahead r) z)
  let μ := cloudy (T.links × Fin m) (Matrix N N ℂ) b
  have i : Integrable (fun x => sand (T.block (fuse J (u + x))) (T.block (fuse J (v + x)))) μ :=
    (sand_mild ((Loom.copy_mild T J).shift u) ((Loom.copy_mild T J).shift v)).int hb
  have i' : Integrable (fun x => sand (T.block (fuse J (u + x))) (T.block (fuse J (v + x))) X) μ :=
    i.apply_continuousLinearMap _
  have w (h h' k k' : Λ) (ω ω' : Ω) : Integrable (fun x => sand
      (word (T.letters h h' ω) (fuse J (u + x))) (word (T.letters k k' ω') (fuse J (v + x)))) μ :=
    (sand_mild ((fuse_wild J _).shift u) ((fuse_wild J _).shift v)).int hb
  have j (h' k' : Λ) (ω ω' : Ω) : Integrable (fun x => sand
      (word (T.letters h h' ω) (fuse J (u + x))) (word (T.letters k k' ω') (fuse J (v + x)))
        (part h' k' X)) μ := (w _ _ _ _ _ _).apply_continuousLinearMap _
  change part h k ((∫ x, sand (T.block (fuse J (u + x))) (T.block (fuse J (v + x))) ∂μ) X) = _
  rw [ContinuousLinearMap.integral_apply i]
  refine ((LinearMap.toContinuousLinearMap (part (N := I) h k)).integral_comp_comm i').symm.trans ?_
  change ∫ x, part h k (sand (T.block (fuse J (u + x))) (T.block (fuse J (v + x))) X) ∂μ = _
  simp only [T.part_block]
  have j0 (h' k' : Λ) (ω ω' : Ω) : Integrable (fun x => share2 Λ Ω •
      sand (word (T.letters h h' ω) (fuse J (u + x))) (word (T.letters k k' ω') (fuse J (v + x)))
        (part h' k' X)) μ := (j h' k' ω ω').smul (share2 Λ Ω)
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
  exact (ContinuousLinearMap.integral_apply (w _ _ _ _ _ _) _).symm

variable {J R}

omit [DecidableEq Λ] in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- **The effect of the noise in the copies on two routes.** -/
theorem Loom.copy_near (c : Cabled J R S) (hb : 0 < b) (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω)
    (z : Cell → G) :
    ‖(Loom.copy_fuzzy T J R hb h k ω h' k' ω' - T.clean S h k ω h' k' ω') z‖ ≤
      (1 + 2*Fintype.card N/b)^(m * (common (T.way h k ω) (T.way h' k' ω')).card) - 1 := by
  have co : (common (T.way h k ω) (T.way h' k' ω')).card =
      (common (T.letters h k ω) (T.letters h' k' ω')).card := by
    have a := common_val (T.letters h k ω) (T.letters h' k' ω')
    rwa [Loom.letters,Loom.letters,inside_val,inside_val] at a
  rw [co,← common_long]
  have q0 : 0 ≤ 2*(Fintype.card N : ℝ)/b := by positivity
  refine norm_le_of_pair (sub_nonneg.mpr (one_le_pow₀ (by linarith only [q0]))) fun X Y => ?_
  let g := Loom.spot_copy T m
  let u := look R g (fold z)
  let v := look R g z
  have q := (sand_mild ((fuse_wild J (T.letters h k ω)).shift u)
    ((fuse_wild J (T.letters h' k' ω')).shift v)).int hb
  have q' : Integrable (fun x => sand (word (T.letters h k ω) (fuse J (u + x)))
      (word (T.letters h' k' ω') (fuse J (v + x))) X) (cloudy (T.links × Fin m) (Matrix N N ℂ) b) :=
    q.apply_continuousLinearMap _
  have p := middle_slots (fun p : T.links × Fin m => J p.2) hb
    (Cabled.iso (J := J) (R := R) fun e : T.links => fold z (T.spot e))
    (Cabled.iso (J := J) (R := R) fun e : T.links => z (T.spot e))
    (long_nodup (m := m) (T.letters_nodup h k ω)) (long_nodup (m := m) (T.letters_nodup h' k' ω'))
    (toMat X) (toMat Y)
  simp only [word_long] at p
  refine le_of_eq_of_le (congrArg abs ?_) p
  change ⟪Y,(∫ x, sand (word (T.letters h k ω) (fuse J (u + x)))
    (word (T.letters h' k' ω') (fuse J (v + x))) ∂cloudy _ _ b) X -
      sand (word (T.letters h k ω) (look S T.spot (fold z)))
        (word (T.letters h' k' ω') (look S T.spot z)) X⟫_ℝ = _
  rw [inner_sub_right,ContinuousLinearMap.integral_apply q,← integral_inner q',
    ← Loom.fuse_look T c,← Loom.fuse_look T c]
  rfl

omit [DecidableEq Λ] in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- The same bound in the form for one copy. -/
theorem Loom.copy_excess (c : Cabled J R S) (hb : 0 < b) {a : ℝ}
    (e : (1 + 2*Fintype.card N/b)^m = 1 + 2*Fintype.card N/a) (h k : Λ) (ω : Ω) (h' k' : Λ)
    (ω' : Ω) (z : Cell → G) :
    ‖(Loom.copy_fuzzy T J R hb h k ω h' k' ω' - T.clean S h k ω h' k' ω') z‖ ≤
      T.excess N a h k ω h' k' ω' := by
  refine (Loom.copy_near T c hb h k ω h' k' ω' z).trans_eq ?_
  rw [pow_mul,e,Loom.excess]

/-! ## Which links are read -/

variable (J R)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Fintype I] [DecidableEq I] [DecidableEq Λ] in
theorem Loom.copy_deck {x y : Cell → G} (h : ∀ e ∈ T.deck, R.ρ (x e) = R.ρ (y e)) :
    look R (Loom.spot_copy T m) x = look R (Loom.spot_copy T m) y ∧
      look R (Loom.spot_copy T m) (fold x) = look R (Loom.spot_copy T m) (fold y) := by
  obtain ⟨a,b⟩ := T.look_deck R h
  exact ⟨funext fun p => congrFun a p.1,funext fun p => congrFun b p.1⟩

omit [DecidableEq Λ] in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Loom.copy_sees (hb : 0 < b) (h k : Λ) (ω : Ω) (h' k' : Λ) (ω' : Ω) :
    Sees T.deck (Loom.copy_fuzzy T J R hb h k ω h' k' ω') := fun x y l => by
  obtain ⟨a,c⟩ := Loom.copy_deck T (m := m) R fun e he => congrArg R.ρ (l e he)
  exact congrArg₂ (smear b (fun x => word (T.letters h k ω) (fuse J x))
    fun x => word (T.letters h' k' ω') (fuse J x)) c a

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Loom.copy_thru (hb : 0 < b) : Thru R T.deck (Loom.copy_blur T J R hb) :=
    ⟨(Loom.copy_blur T J R hb).continuous,fun x y l => by
  obtain ⟨a,c⟩ := Loom.copy_deck T (m := m) R l
  exact congrArg₂ (smear b (Loom.copy T J) (Loom.copy T J)) c a⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Loom.copy_ahead (hb : 0 < b) : Ahead (Loom.copy_blur T J R hb) :=
  slab_ahead T.deck_slab (Loom.copy_thru T J R hb).sees

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Loom.copy_pair (hb : 0 < b) {ψ : C(Cell → G,Frob (Λ × I))}
    (h : Pair R (Frob (Λ × I)) ψ) : Pair R (Frob (Λ × I)) (trans (Loom.copy_blur T J R hb) r ψ) :=
  pair_trans (fun e he => by
    obtain ⟨a,b,c,_⟩ := T.deck_flat e he
    exact ⟨a,b,c⟩) (Loom.copy_thru T J R hb) h

variable {J R}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem Loom.clean_thru (c : Cabled J R S) : Thru R T.deck (T.carry S) :=
  ⟨(T.carry S).continuous,fun x y l => (T.plain_thru S).fiber x y fun e he => c.fiber (l e he)⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem Loom.clean_pair (c : Cabled J R S) {ψ : C(Cell → G,Frob (Λ × I))}
    (h : Pair R (Frob (Λ × I)) ψ) : Pair R (Frob (Λ × I)) (trans (T.carry S) r ψ) :=
  pair_trans (fun e he => by
    obtain ⟨a,b,c,_⟩ := T.deck_flat e he
    exact ⟨a,b,c⟩) (Loom.clean_thru T c) h

end

end
end Theory.WilsonCopies
