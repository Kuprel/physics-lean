import math.WilsonClustering

/-!
# Local estimates on the infinite lattice

Links of ℤ^d are called cells. `heat` averages an observable over one link
with the Wilson weight of the six plaquettes around it. `local_decay` is the
estimate behind the infinite-volume theory. It bounds a functional which is
unchanged by `heat` on the links of a finite region with positive label d.
The bound decays like q^d with the label on the support of the observable,
for any rate q between 576 β and 1.
-/
set_option autoImplicit false
namespace Theory.WilsonInfinite
open Filter Topology MeasureTheory Real Finset Theory.WilsonTransfer Theory.WilsonLocal
noncomputable section

/-! ## Single-link estimates with a general rate -/

section
variable {I : Type} [DecidableEq I]

/-- Oscillations after an average over the link i. The oscillation at i is removed, and a
fraction ε of it passes to each neighbour. -/
def spread (ε : ℝ) (n : I → Finset I) (i : I) (a : I → ℝ) (j : I) : ℝ :=
  a j - (if j = i then a j else 0) + (if j ∈ n i then ε * a i else 0)

theorem spread_drop [Fintype I] {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (small : 48 * ε * K ≤ 1)
    {n : I → Finset I} {a w : I → ℝ} (ha : ∀ j, 0 ≤ a j) (hw : ∀ j, 0 ≤ w j)
    (size : ∀ i, (n i).card ≤ 24) (near : ∀ i, ∀ j ∈ n i, w j ≤ K * w i) (i : I) :
    ∑ j, spread ε n i a j * w j ≤ (∑ j, a j * w j) - a i * w i / 2 := by
  have l : (∑ j ∈ n i, w j) ≤ (24 : ℝ) * (K * w i) := by
    have v := sum_le_card_nsmul (n i) w (K * w i) (near i)
    rw [nsmul_eq_mul] at v
    exact v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size i) (mul_nonneg hK (hw i)))
  have b := mul_le_mul_of_nonneg_left l (mul_nonneg hε (ha i))
  have c := mul_le_mul_of_nonneg_right small (mul_nonneg (ha i) (hw i))
  simp only [spread,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  linarith only [b,c]

variable [Fintype I] {G : Type} [TopologicalSpace G]

/-- Iterate the single-link estimates. A functional which ignores averages over links of
weight below one is bounded by the weighted oscillations. -/
theorem decay_rate [Nonempty I] [Nonempty G] {ε K : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (small : 48 * ε * K ≤ 1) {n : I → Finset I} {w : I → ℝ}
    (hw : ∀ j, 0 ≤ w j) (size : ∀ i, (n i).card ≤ 24)
    (near : ∀ i, ∀ j ∈ n i, w j ≤ K * w i)
    (L : C(I → G,ℝ) → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (const : ∀ c, L (ContinuousMap.const _ c) = 0)
    (lip : ∀ f g : C(I → G,ℝ), ∀ B : ℝ, (∀ x, |f x - g x| ≤ B) → |L f - L g| ≤ M * B)
    (move : ∀ (f : C(I → G,ℝ)) a, Osc f a → ∀ i,
      ∃ g : C(I → G,ℝ), Osc g (spread ε n i a) ∧ (∀ x, |f x - g x| ≤ a i) ∧
        (w i < 1 → L f = L g))
    {f : C(I → G,ℝ)} {a : I → ℝ} (hf : Osc f a) :
    |L f| ≤ 2*M * ∑ i, a i * w i := by
  have K0 : 0 ≤ K := zero_le_one.trans hK
  let N := (Fintype.card I : ℝ)
  have hN : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have p : 0 < N := zero_lt_one.trans_le hN
  let q := 1 - 1/(2*N)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hN]))
  have sq : q < 1 := sub_lt_self _ (by positivity)
  have aux (k : ℕ) (F : C(I → G,ℝ)) (b : I → ℝ) (h : Osc F b) :
      |L F| ≤ 2*M * (∑ i, b i * w i) + M * q^k * ∑ i, b i := by
    induction k generalizing F b with
    | zero =>
      let x : I → G := fun _ => Classical.arbitrary G
      have r := lip F (ContinuousMap.const _ (F x)) (∑ i, b i) (fun y => h.all y x)
      rw [const,sub_zero] at r
      rw [pow_zero,mul_one]
      exact r.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (sum_nonneg fun i _ => mul_nonneg (h.pos i) (hw i))))
    | succ k ih =>
      obtain ⟨i,_,hi⟩ := univ.exists_max_image b univ_nonempty
      obtain ⟨g,eg,mg,far⟩ := move F b h i
      have err : |L F - L g| ≤ M * (b i * w i) := by
        rcases lt_or_ge (w i) 1 with t|t
        · rw [far t,sub_self,abs_zero]
          exact mul_nonneg hm (mul_nonneg (h.pos i) (hw i))
        exact (lip F g _ mg).trans
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (h.pos i) t) hm)
      have dw := spread_drop hε K0 small h.pos hw size near i
      have su : (∑ j, spread ε n i b j) ≤ q * ∑ j, b j := by
        have a := spread_drop hε K0 small h.pos (w := fun _ => 1) (fun _ => zero_le_one) size
          (fun _ _ _ => by rwa [mul_one]) i
        simp only [mul_one] at a
        have mx : ∑ j, b j ≤ N * b i := by
          simpa [nsmul_eq_mul,N] using sum_le_card_nsmul univ b (b i) hi
        refine a.trans ?_
        dsimp only [q]
        rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
        exact sub_le_sub_left ((div_le_iff₀ (by positivity)).mpr (by linarith only [mx])) _
      have d := mul_le_mul_of_nonneg_left dw (show 0 ≤ 2*M by positivity)
      have v := mul_le_mul_of_nonneg_left su (show 0 ≤ M * q^k by positivity)
      have e : |L F| ≤ |L F - L g| + |L g| := by
        simpa only [sub_add_cancel] using abs_add_le (L F - L g) (L g)
      rw [pow_succ]
      linarith only [e,err,d,v,ih g _ eg]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one hq sq
  have z := (((t.const_mul M).mul_const (∑ i, a i)).const_add (2*M * ∑ i, a i * w i))
  simpa using ge_of_tendsto z (Eventually.of_forall fun k => aux k f a hf)

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]

/-- Averaging over the link i moves at most a fraction 1 - δ of its oscillation. -/
theorem resample_spread [Nonempty G] (T : Step (I → G)) (i : I) {f : C(I → G,ℝ)} {a : I → ℝ}
    (hf : Osc f a) {n : I → Finset I}
    (own : ∀ x y, Apart i x y → ∀ z, T.K x z = T.K y z)
    (outside : ∀ j ∉ n i, ∀ x y, Apart j x y → ∀ z, T.K x z = T.K y z) :
    Osc (resample T i f) (spread (1 - T.δ) n i a) := by
  intro j x y h
  by_cases e : j = i
  · subst j
    rw [fixed T i (own x y h) f h,sub_self,abs_zero,spread,if_pos rfl,sub_self,zero_add]
    split
    · exact mul_nonneg (sub_nonneg.mpr T.le) (hf.pos i)
    exact le_rfl
  have b : |avg T x (vary i f x) - avg T x (vary i f y)| ≤ a j :=
    avg_close T x _ _ _ (fun z => hf j _ _ (replace_apart i j h z))
  change |avg T x (vary i f x) - avg T y (vary i f y)| ≤ _
  rw [spread,if_neg e,sub_zero]
  refine (abs_sub_le _ (avg T x (vary i f y)) _).trans (add_le_add b ?_)
  split
  · exact avg_range T x y (vary i f y) (a i) (fun z w => hf i _ _ (replace_same i y z w))
  next hj =>
    rw [avg_eq T (outside j hj x y h),sub_self,abs_zero]

end

/-! ## Plaquettes around a link -/

section
variable [Extra]
variable {V : Type} [AddCommGroup V] [DecidableEq V] (u : Axis → V)

/-- The second direction of a plane containing i. -/
def other (i : Axis) (p : Plane) : Axis := if p.val.1 = i then p.val.2 else p.val.1

/-- The plaquettes containing a link: two in each plane which contains its direction. In four
dimensions there are six. -/
def around (e : V × Axis) : Finset (V × Plane) :=
  (touching e.2).image (fun p => (e.1,p)) ∪
    (touching e.2).image (fun p => (e.1 - u (other e.2 p),p))

theorem mem_around (e : V × Axis) (p : V × Plane) :
    p ∈ around u e ↔ e ∈ (grid u).links p := by
  obtain ⟨x,i⟩ := e
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      have t : q.val.1 = i ∨ q.val.2 = i := (mem_filter.mp hq).2
      rcases t with t|t <;> simp [Sides.links,grid,← t]
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have t : q.val.1 = i ∨ q.val.2 = i := (mem_filter.mp hq).2
    by_cases e : q.val.1 = i
    · simp [Sides.links,grid,other,e]
    simp [Sides.links,grid,other,e,t.resolve_left e]
  intro h
  obtain ⟨y,p⟩ := p
  simp only [Sides.links,grid,mem_insert,mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_union_left _ (mem_image.mpr ⟨p,by simp [touching],rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨p,by simp [touching],
      by simp [other,p.property.ne]⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨p,by simp [touching],by simp [other]⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨p,by simp [touching],rfl⟩)

/-- The same sum on ℤ^d and on a torus, written without reference to the lattice size. -/
theorem sum_around (hu : ∀ k, u k ≠ 0) (e : V × Axis) (h : V × Plane → ℝ) :
    ∑ p ∈ around u e, h p =
      ∑ p ∈ touching e.2, (h (e.1,p) + h (e.1 - u (other e.2 p),p)) := by
  have d : Disjoint ((touching e.2).image (fun p => (e.1,p)))
      ((touching e.2).image (fun p => (e.1 - u (other e.2 p),p))) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,hb⟩ := mem_image.mp hq
    exact hu (other e.2 b) (sub_eq_self.mp (congrArg Prod.fst hb))
  unfold around
  rw [sum_union d,sum_image (fun _ _ _ _ h => congrArg Prod.snd h),
    sum_image (fun _ _ _ _ h => congrArg Prod.snd h),sum_add_distrib]

/-- Links sharing a plaquette with e. -/
def nearby (e : V × Axis) : Finset (V × Axis) := (around u e).biUnion (grid u).links

end

section
variable {V : Type} [AddCommGroup V] [DecidableEq V] (u : Axis → V)

/-! The number six belongs to four dimensions. -/

theorem around_card (e : V × Axis) : (around u e).card ≤ 6 :=
  (card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by rw [three]))

theorem nearby_card (e : V × Axis) : (nearby u e).card ≤ 24 := by
  refine card_biUnion_le.trans ?_
  have b := sum_le_card_nsmul (around u e) (fun p => ((grid u).links p).card) 4
    (fun p _ => (grid u).four p)
  rw [smul_eq_mul] at b
  exact b.trans (Nat.mul_le_mul_right 4 (around_card u e))

end

section
variable {I G P : Type} [DecidableEq I] [Group G]

theorem face_local (S : Sides I P) (p : P) {x y : I → G}
    (h : ∀ i ∈ S.links p, x i = y i) : S.face p x = S.face p y := by
  unfold Sides.face
  rw [h (S.a p) (by simp [Sides.links]),h (S.b p) (by simp [Sides.links]),
    h (S.c p) (by simp [Sides.links]),h (S.d p) (by simp [Sides.links])]

end

/-! ## Cells and finite boxes -/

section
variable [Extra]
/-- Links of the infinite lattice ℤ^d. -/
abbrev Cell := (Axis → ℤ) × Axis

/-- Reduce a link modulo the period. -/
def wrap (L : ℕ) (e : Cell) : Link L := (fun a => ((e.1 a : ℤ) : ZMod L),e.2)

/-- A periodic configuration read on the infinite lattice. -/
def unroll {G : Type} (L : ℕ) (x : Link L → G) : Cell → G := fun e => x (wrap L e)

def shift {G : Type} (a : Axis → ℤ) (x : Cell → G) : Cell → G := fun e => x (e.1 + a,e.2)

/-- The observable f depends only on the links in s. -/
def Uses {G : Type} [TopologicalSpace G] (s : Finset Cell) (f : C(Cell → G,ℝ)) : Prop :=
  ∀ x y : Cell → G, (∀ e ∈ s, x e = y e) → f x = f y

theorem Uses.mono {G : Type} [TopologicalSpace G] {s t : Finset Cell} {f : C(Cell → G,ℝ)}
    (h : Uses s f) (st : s ⊆ t) : Uses t f :=
  fun x y e => h x y (fun i hi => e i (st hi))

def unit (i : Axis) : Axis → ℤ := Pi.single i 1

theorem unit_ne (i : Axis) : unit i ≠ 0 := by
  intro h
  simpa [unit] using congrFun h i

theorem links_close (p : (Axis → ℤ) × Plane) {i j : Cell} (hi : i ∈ (grid unit).links p)
    (hj : j ∈ (grid unit).links p) (a : Axis) : (i.1 a - j.1 a).natAbs ≤ 1 := by
  have c (k : Axis) : (p.1 + unit k) a = p.1 a ∨ (p.1 + unit k) a = p.1 a + 1 := by
    by_cases h : a = k
    · right; simp [unit,h]
    left; simp [unit,h]
  have b (e : Cell) (h : e ∈ (grid unit).links p) : e.1 a = p.1 a ∨ e.1 a = p.1 a + 1 := by
    simp only [Sides.links,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact c _
    · exact c _
    · exact Or.inl rfl
  have x := b i hi
  have y := b j hj
  omega

/-- Largest coordinate of the base point in absolute value. -/
def size (e : Cell) : ℕ := univ.sup fun a => (e.1 a).natAbs

theorem coord_le (e : Cell) (a : Axis) : (e.1 a).natAbs ≤ size e :=
  le_sup (f := fun a => (e.1 a).natAbs) (mem_univ a)

theorem size_slow (p : (Axis → ℤ) × Plane) {i j : Cell} (hi : i ∈ (grid unit).links p)
    (hj : j ∈ (grid unit).links p) : size i ≤ size j + 1 := by
  refine Finset.sup_le fun a _ => ?_
  have x := links_close p hi hj a
  have y := coord_le j a
  omega

def box (m : ℕ) : Finset Cell := (Fintype.piFinset fun _ => Finset.Icc (-(m:ℤ)) m) ×ˢ univ

theorem mem_box {m : ℕ} {e : Cell} : e ∈ box m ↔ size e ≤ m := by
  simp only [box,mem_product,Fintype.mem_piFinset,mem_Icc,mem_univ,and_true,size,
    Finset.sup_le_iff,true_implies]
  exact forall_congr' fun a => by omega

theorem box_nonempty (m : ℕ) : (box m).Nonempty :=
  ⟨(0,0),mem_box.mpr (Finset.sup_le fun a _ => by simp)⟩

theorem nearby_box {m : ℕ} {e : Cell} (h : size e < m) : nearby unit e ⊆ box m := by
  intro j hj
  obtain ⟨p,hp,q⟩ := mem_biUnion.mp hj
  have l := size_slow p q ((mem_around unit e p).mp hp)
  exact mem_box.mpr (by omega)

end

/-! ## Averages over one link -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (β : ℝ)

/-- Wilson weight of the plaquettes containing the link e. -/
def bond (e : Cell) (x : Cell → G) : ℝ :=
  exp (-β * ∑ p ∈ around unit e, (1 - R.trace ((grid unit).face p x)))

theorem bond_cont (e : Cell) : Continuous (bond R β e) := by
  unfold bond
  refine (continuous_const.mul (continuous_finsetSum _ fun p _ =>
    continuous_const.sub (R.cont_trace.comp ?_))).rexp
  unfold Sides.face
  fun_prop

omit [IsTopologicalGroup G] in
theorem bond_local (e : Cell) {x y : Cell → G} (h : ∀ i ∈ nearby unit e, x i = y i) :
    bond R β e x = bond R β e y := by
  unfold bond
  refine congrArg (fun r => exp (-β * r)) (sum_congr rfl fun p hp => ?_)
  rw [face_local (grid unit) p (fun i hi => h i (mem_biUnion.mpr ⟨p,hp,hi⟩))]

omit [Group G] [IsTopologicalGroup G] in
theorem set_cont (e : Cell) :
    Continuous (fun p : (Cell → G) × G => Function.update p.1 e p.2) :=
  continuous_fst.update e continuous_snd

variable [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν]

theorem heat_int (e : Cell) (x : Cell → G) {f : (Cell → G) → ℝ} (hf : Continuous f) :
    Integrable (fun g => bond R β e (Function.update x e g) * f (Function.update x e g)) ν :=
  (((bond_cont R β e).mul hf).comp ((set_cont e).comp
    ((continuous_const (y := x)).prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem heat_mass (e : Cell) (x : Cell → G) :
    0 < ∫ g, bond R β e (Function.update x e g) ∂ν := by
  have i := heat_int R β ν e x (f := fun _ => 1) continuous_const
  simp only [mul_one] at i
  have h (g : G) : 0 < bond R β e (Function.update x e g) := exp_pos _
  refine (integral_pos_iff_support_of_nonneg (fun g => (h g).le) i).mpr ?_
  have s : Function.support (fun g => bond R β e (Function.update x e g)) = Set.univ :=
    Set.eq_univ_of_forall fun g => (h g).ne'
  rw [s,measure_univ]
  exact one_pos

/-- Conditional average over the link e, given all other links. -/
def heat (e : Cell) (f : C(Cell → G,ℝ)) : C(Cell → G,ℝ) :=
  ⟨fun x => (∫ g, bond R β e (Function.update x e g) * f (Function.update x e g) ∂ν) /
      ∫ g, bond R β e (Function.update x e g) ∂ν,
    (average_cont ν (f := fun x g => bond R β e (Function.update x e g) *
      f (Function.update x e g)) (((bond_cont R β e).mul f.continuous).comp (set_cont e))).div
      (average_cont ν (f := fun x g => bond R β e (Function.update x e g))
        ((bond_cont R β e).comp (set_cont e))) (fun x => (heat_mass R β ν e x).ne')⟩

theorem heat_apply (e : Cell) (f : C(Cell → G,ℝ)) (x : Cell → G) :
    heat R β ν e f x = (∫ g, bond R β e (Function.update x e g) * f (Function.update x e g) ∂ν) /
      ∫ g, bond R β e (Function.update x e g) ∂ν := rfl

theorem heat_close (e : Cell) {f g : C(Cell → G,ℝ)} {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε)
    (x : Cell → G) : |heat R β ν e f x - heat R β ν e g x| ≤ ε := by
  have p := heat_mass R β ν e x
  have i := heat_int R β ν e x (f := fun _ => 1) continuous_const
  simp only [mul_one] at i
  rw [heat_apply,heat_apply,← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p,
    ← integral_sub (heat_int R β ν e x f.continuous) (heat_int R β ν e x g.continuous),
    ← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <| integral_mono
    ((heat_int R β ν e x f.continuous).sub (heat_int R β ν e x g.continuous)).norm
    (i.const_mul ε) (fun z => ?_)
  have b : 0 ≤ bond R β e (Function.update x e z) := (exp_pos _).le
  simp only [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg b]
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h _) b

/-- A factor which does not depend on e passes through the average. -/
theorem heat_mul (e : Cell) (F f : C(Cell → G,ℝ))
    (h : ∀ x g, F (Function.update x e g) = F x) :
    heat R β ν e (F*f) = F * heat R β ν e f := by
  ext x
  simp only [heat_apply,ContinuousMap.mul_apply,h,mul_left_comm _ (F x),integral_const_mul,
    mul_div_assoc]

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)

/-- The weight around one link is within 12 β of one. -/
theorem bond_near [Nonempty N] {β : ℝ} (hb : 0 ≤ β) (e : Cell) (x : Cell → G) :
    1 - 12*β ≤ bond R β e x ∧ bond R β e x ≤ 1 := by
  let q (p : (Axis → ℤ) × Plane) := 1 - R.trace ((grid unit).face p x)
  have r (p) : 0 ≤ q p ∧ q p ≤ 2 := by
    obtain ⟨l,u⟩ := abs_le.mp (R.bound ((grid unit).face p x))
    exact ⟨sub_nonneg.mpr u,by unfold q; linarith only [l]⟩
  have a : 0 ≤ ∑ p ∈ around unit e, q p := sum_nonneg fun p _ => (r p).1
  have b : ∑ p ∈ around unit e, q p ≤ 12 := by
    have b := sum_le_card_nsmul (around unit e) q 2 (fun p _ => (r p).2)
    rw [nsmul_eq_mul] at b
    have l : ((around unit e).card : ℝ) ≤ 6 := by exact_mod_cast around_card unit e
    linarith only [b,l]
  have c := mul_nonneg hb a
  have d := mul_le_mul_of_nonneg_left b hb
  change 1 - 12*β ≤ exp (-β * ∑ p ∈ around unit e, q p) ∧ exp (-β * ∑ p ∈ around unit e, q p) ≤ 1
  rw [neg_mul]
  exact ⟨le_trans (by linarith only [d]) (one_sub_le_exp_neg _),
    exp_le_one_iff.mpr (neg_nonpos.mpr c)⟩

theorem bond_range [Nonempty N] {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152) (e : Cell)
    (x : Cell → G) : 95/96 ≤ bond R β e x ∧ bond R β e x ≤ 1 := by
  have h := bond_near R hb e x
  exact ⟨by linarith only [h.1,hs],h.2⟩

end

/-! ## Finite regions -/

section
variable [Extra]
variable {G : Type} [Group G] (B : Finset Cell)

/-- Extend a configuration on B by the identity. -/
def fill (y : B → G) : Cell → G := fun e => if h : e ∈ B then y ⟨e,h⟩ else 1

def part (x : Cell → G) : B → G := fun i => x i.1

theorem fill_part (x : Cell → G) (e : Cell) (h : e ∈ B) : fill B (part B x) e = x e := by
  simp [fill,part,h]

omit [Group G] in
theorem part_update (x : Cell → G) (i : B) (g : G) :
    part B (Function.update x i.1 g) = Function.update (part B x) i g := by
  funext j
  by_cases h : j = i
  · subst h
    simp [part]
  rw [Function.update_of_ne h,part,Function.update_of_ne (fun e => h (Subtype.ext e)),part]

variable [TopologicalSpace G]

theorem fill_cont : Continuous (fill (G := G) B) := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ B
  · simpa only [fill,h,dite_true] using continuous_apply _
  simpa only [fill,h,dite_false] using continuous_const

omit [Group G] in
theorem part_cont : Continuous (part (G := G) B) := continuous_pi fun i => continuous_apply i.1

def fillMap : C(B → G,Cell → G) := ⟨fill B,fill_cont B⟩

def partMap : C(Cell → G,B → G) := ⟨part B,part_cont B⟩

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν]

omit [Group G] [IsTopologicalGroup G] in
/-- Resampling with a product prior only integrates over the chosen link. -/
theorem resample_link {I : Type} [DecidableEq I] [Fintype I] (T : Step (I → G))
    (hT : T.μ = Measure.pi fun _ : I => ν) (i : I) {k : (I → G) → ℝ} (hk : Continuous k)
    (hK : ∀ x z, T.K x z = k (replace i x z)) (f : C(I → G,ℝ)) (x : I → G) :
    resample T i f x =
      (∫ g, k (Function.update x i g) * f (Function.update x i g) ∂ν) /
        ∫ g, k (Function.update x i g) ∂ν := by
  have c : Continuous fun g : G => Function.update x i g := continuous_const.update i continuous_id
  change (∫ z, T.K x z * f (replace i x z) ∂T.μ) /
    (∫ z, T.K x z * (1 : C(I → G,ℝ)) z ∂T.μ) = _
  simp only [hK,ContinuousMap.one_apply,mul_one]
  rw [hT]
  congr 1
  · exact integral_comp_eval (μ := fun _ : I => ν) (i := i)
      (f := fun g => k (Function.update x i g) * f (Function.update x i g))
      ((hk.comp c).mul (f.continuous.comp c)).aestronglyMeasurable
  exact integral_comp_eval (μ := fun _ : I => ν) (i := i)
    (f := fun g => k (Function.update x i g)) (hk.comp c).aestronglyMeasurable

variable (B : Finset Cell) {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)

/-- Resampling of one link inside a finite region. -/
def boxStep (i : B) : Step (B → G) where
  μ := Measure.pi (fun _ : B => ν)
  prob := inferInstance
  K x z := bond R β i.1 (fill B (replace i x z))
  cont := ((bond_cont R β i.1).comp (fill_cont B)).comp (replace_cont i)
  δ := 1 - 12*β
  pos := by linarith only [hs]
  le := by linarith only [hb]
  range x z := bond_near R hb i.1 _

theorem box_resample (i : B) (hi : nearby unit i.1 ⊆ B) (f : C(B → G,ℝ)) :
    (resample (boxStep R ν B hb hs i) i f).comp (partMap B) =
      heat R β ν i.1 (f.comp (partMap B)) := by
  ext x
  have a (g : G) : bond R β i.1 (fill B (Function.update (part B x) i g)) =
      bond R β i.1 (Function.update x i.1 g) := by
    rw [← part_update]
    exact bond_local R β i.1 fun j hj => fill_part B _ j (hi hj)
  have b (g : G) : (f.comp (partMap B)) (Function.update x i.1 g) =
      f (Function.update (part B x) i g) := congrArg f (part_update B x i g)
  change resample (boxStep R ν B hb hs i) i f (part B x) = _
  rw [resample_link ν (boxStep R ν B hb hs i) rfl i
    ((bond_cont R β i.1).comp (fill_cont B)) (fun _ _ => rfl),heat_apply]
  simp only [Function.comp_apply,a,b]

include hb hs in
/-- A functional which is unchanged by averaging over the links of B with d ≠ 0
is small on observables supported where d is large. The bound does not
involve the size of B. The rate q can be any number between 576 β and 1. -/
theorem local_decay {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 576*β ≤ q)
    {B : Finset Cell} (hB : B.Nonempty) (d : Cell → ℕ)
    (slow : ∀ p, ∀ i ∈ (grid unit).links p, ∀ j ∈ (grid unit).links p, d i ≤ d j + 1)
    (inner : ∀ e ∈ B, d e ≠ 0 → nearby unit e ⊆ B)
    (L : C(Cell → G,ℝ) → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (const : ∀ c, L (ContinuousMap.const _ c) = 0)
    (lip : ∀ f g : C(Cell → G,ℝ), ∀ D : ℝ, (∀ x, |f x - g x| ≤ D) → |L f - L g| ≤ M * D)
    (fix : ∀ e ∈ B, d e ≠ 0 → ∀ f, Uses B f → L f = L (heat R β ν e f))
    {s : Finset Cell} (hsB : s ⊆ B) {f : C(Cell → G,ℝ)} (hf : Uses s f)
    {A : ℝ} (hA : ∀ x, |f x| ≤ A) {r : ℕ} (far : ∀ e ∈ s, r ≤ d e) :
    |L f| ≤ 4 * M * A * s.card * q^r := by
  have : Nonempty B := hB.to_subtype
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 1)
  let w (i : B) := q^(d i.1)
  let a (i : B) := if i.1 ∈ s then 2 * A else 0
  let n (i : B) : Finset B := univ.filter fun j => j.1 ∈ nearby unit i.1
  let F : C(B → G,ℝ) := f.comp (fillMap B)
  have e : F.comp (partMap B) = f := by
    ext x
    exact hf _ _ (fun j hj => fill_part B x j (hsB hj))
  have w0 (i) : 0 ≤ w i := by unfold w; positivity
  have sz (i) : (n i).card ≤ 24 :=
    (card_le_card_of_injOn Subtype.val (fun j hj => (mem_filter.mp hj).2)
      Subtype.val_injective.injOn).trans (nearby_card unit i.1)
  have nr (i) (j) (h : j ∈ n i) : w j ≤ q⁻¹ * w i := by
    obtain ⟨p,hp,hj⟩ := mem_biUnion.mp (mem_filter.mp h).2
    have l := slow p i.1 ((mem_around unit i.1 p).mp hp) j.1 hj
    rw [inv_mul_eq_div,le_div_iff₀ hq,← pow_succ]
    exact pow_le_pow_of_le_one hq.le hq1 l
  have o : Osc F a := by
    intro i x y h
    unfold a
    split
    · exact (abs_sub _ _).trans ((add_le_add (hA _) (hA _)).trans_eq (two_mul A).symm)
    next hi =>
      have k : F x = F y := hf _ _ fun j hj => by
        have m := hsB hj
        change fill B x j = fill B y j
        simp only [fill,m,dite_true]
        exact h ⟨j,m⟩ (by rintro rfl; exact hi hj)
      rw [k,sub_self,abs_zero]
  have k := decay_rate (ε := 12*β) (by linarith only [hb]) ((one_le_inv₀ hq).mpr hq1) (by
      rw [← div_eq_mul_inv,div_le_one hq]
      linarith only [hr]) w0 sz nr (fun g => L (g.comp (partMap B))) hm (fun c => const c)
    (fun g h D k => lip _ _ D (fun x => k (part B x))) (by
      intro g b hg i
      let T := boxStep R ν B hb hs i
      have o : 1 - T.δ = 12*β := sub_sub_cancel _ _
      refine ⟨resample T i g,o ▸ resample_spread T i hg ?_ ?_,shift_bound T i hg,fun hi => ?_⟩
      · intro x y h z
        change bond R β i.1 (fill B (replace i x z)) = bond R β i.1 (fill B (replace i y z))
        rw [replace_eq h]
      · intro j hj x y h z
        refine bond_local R β i.1 fun c hc => ?_
        by_cases m : c ∈ B
        · simp only [fill,m,dite_true]
          exact replace_apart i j h z ⟨c,m⟩
            (by rintro rfl; exact hj (mem_filter.mpr ⟨mem_univ _,hc⟩))
        simp only [fill,m,dite_false]
      have di : d i.1 ≠ 0 := by
        intro k
        simp [w,k] at hi
      have u : Uses B (g.comp (partMap B)) := fun x y h =>
        congrArg g (funext fun j => h j.1 j.2)
      change L (g.comp (partMap B)) = L ((resample T i g).comp (partMap B))
      rw [fix i.1 i.2 di _ u,box_resample R ν B hb hs i (inner i.1 i.2 di)]) o
  have t : ∑ i, a i * w i ≤ s.card * (2 * A * q^r) := by
    have c := sum_coe_sort B (fun e => (if e ∈ s then 2 * A else 0) * q^(d e))
    refine c.trans_le ?_
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsB]
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.le hq1 (far i hi)) (by positivity)
  simp only [e] at k
  refine k.trans ((mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_)
  ring

end

end
end Theory.WilsonInfinite
