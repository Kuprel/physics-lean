import math.WilsonClustering

/-!
# Local estimates on the infinite lattice

Links of ℤ⁴ are called cells. `heat` averages an observable over one link
with the Wilson weight of the six plaquettes around it. `local_decay` is the
estimate behind the infinite-volume theory. It bounds a functional which is
unchanged by `heat` on the links of a finite region with positive label d.
The bound decays with the label on the support of the observable.
-/
set_option autoImplicit false
namespace Theory.WilsonInfinite
open Filter Topology MeasureTheory Real Finset Theory.WilsonTransfer Theory.WilsonLocal
noncomputable section

/-! ## Plaquettes around a link -/

section
variable {V : Type} [AddCommGroup V] [DecidableEq V] (u : Axis → V)

/-- The second direction of a plane containing i. -/
def other (i : Axis) (p : Plane) : Axis := if p.val.1 = i then p.val.2 else p.val.1

/-- The six plaquettes containing a link: two in each of three planes. -/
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

/-- The same sum on ℤ⁴ and on a torus, written without reference to the lattice size. -/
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

theorem around_card (e : V × Axis) : (around u e).card ≤ 6 :=
  (card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by rw [three]))

/-- Links sharing a plaquette with e. -/
def nearby (e : V × Axis) : Finset (V × Axis) := (around u e).biUnion (grid u).links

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
/-- Links of the infinite lattice ℤ⁴. -/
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

omit [IsTopologicalGroup G] in
theorem bond_range [Nonempty N] {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152) (e : Cell)
    (x : Cell → G) : 95/96 ≤ bond R β e x ∧ bond R β e x ≤ 1 := by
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
  have d : β * ∑ p ∈ around unit e, q p ≤ 1/1152 * 12 := mul_le_mul hs b a (by norm_num)
  change 95/96 ≤ exp (-β * ∑ p ∈ around unit e, q p) ∧ exp (-β * ∑ p ∈ around unit e, q p) ≤ 1
  rw [neg_mul]
  exact ⟨le_trans (by linarith only [d]) (one_sub_le_exp_neg _),
    exp_le_one_iff.mpr (neg_nonpos.mpr c)⟩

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

/-! ## Finite regions -/

section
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
  δ := 95/96
  pos := by norm_num
  le := by norm_num
  range x z := bond_range R hb hs i.1 _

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
involve the size of B. -/
theorem local_decay {B : Finset Cell} (hB : B.Nonempty) (d : Cell → ℕ)
    (slow : ∀ p, ∀ i ∈ (grid unit).links p, ∀ j ∈ (grid unit).links p, d i ≤ d j + 1)
    (inner : ∀ e ∈ B, d e ≠ 0 → nearby unit e ⊆ B)
    (L : C(Cell → G,ℝ) → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (const : ∀ c, L (ContinuousMap.const _ c) = 0)
    (lip : ∀ f g : C(Cell → G,ℝ), ∀ D : ℝ, (∀ x, |f x - g x| ≤ D) → |L f - L g| ≤ M * D)
    (fix : ∀ e ∈ B, d e ≠ 0 → ∀ f, Uses B f → L f = L (heat R β ν e f))
    {s : Finset Cell} (hsB : s ⊆ B) {f : C(Cell → G,ℝ)} (hf : Uses s f)
    {A : ℝ} (hA : ∀ x, |f x| ≤ A) {r : ℕ} (far : ∀ e ∈ s, r ≤ d e) :
    |L f| ≤ 4 * M * A * s.card * (1/2 : ℝ)^r := by
  have : Nonempty B := hB.to_subtype
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 1)
  let w (i : B) := (1/2 : ℝ)^(d i.1)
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
  have nr (i) (j) (h : j ∈ n i) : w j ≤ 2 * w i := by
    obtain ⟨p,hp,hj⟩ := mem_biUnion.mp (mem_filter.mp h).2
    have l := slow p i.1 ((mem_around unit i.1 p).mp hp) j.1 hj
    have q : (1/2 : ℝ)^(d j.1 + 1) ≤ (1/2 : ℝ)^d i.1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) l
    rw [pow_succ] at q
    unfold w
    linarith only [q]
  have o : Osc F a := by
    intro i x y h
    unfold a
    split
    · exact (abs_sub _ _).trans ((add_le_add (hA _) (hA _)).trans_eq (two_mul A).symm)
    next hi =>
      have q : F x = F y := hf _ _ fun j hj => by
        have m := hsB hj
        change fill B x j = fill B y j
        simp only [fill,m,dite_true]
        exact h ⟨j,m⟩ (by rintro rfl; exact hi hj)
      rw [q,sub_self,abs_zero]
  have k := decay w0 sz nr (fun g => L (g.comp (partMap B))) hm (fun c => const c)
    (fun g h D q => lip _ _ D (fun x => q (part B x))) (by
      intro g b hg i
      let T := boxStep R ν B hb hs i
      refine ⟨resample T i g,resample_osc T i hg rfl ?_ ?_,shift_bound T i hg,fun hi => ?_⟩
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
        intro q
        simp [w,q] at hi
      have u : Uses B (g.comp (partMap B)) := fun x y h =>
        congrArg g (funext fun j => h j.1 j.2)
      change L (g.comp (partMap B)) = L ((resample T i g).comp (partMap B))
      rw [fix i.1 i.2 di _ u,box_resample R ν B hb hs i (inner i.1 i.2 di)]) o
  have t : ∑ i, a i * w i ≤ s.card * (2 * A * (1/2 : ℝ)^r) := by
    have c := sum_coe_sort B (fun e => (if e ∈ s then 2 * A else 0) * (1/2 : ℝ)^(d e))
    refine c.trans_le ?_
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsB]
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (far i hi)) (by positivity)
  simp only [e] at k
  refine k.trans ((mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_)
  ring

end

end
end Theory.WilsonInfinite
