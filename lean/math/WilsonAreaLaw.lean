import math.WilsonSlabs

/-!
# An area law on the four-dimensional lattice, uniform in the volume

Take Wilson's measure on the periodic lattice with side L. A rectangular
loop has T links in direction a and r links in another direction j. Its mean
normalized trace is at most

  8 N³ (32 N² 2⁻ʳ)ᵀ   for 0 ≤ β ≤ 1/1152, 2r ≤ L and T ≤ L,

where N is the size of the unitary representation. The volume does not enter.
Up to factors exponential in the sides, the bound is 2 to the power −rT. The
only assumption on the gauge group is a central element z for which 1 − ρ(z)
is invertible, for example a nontrivial centre of SU(N) in the defining
representation. Some assumption of this kind is needed: a trivial representation
has all loops equal to one.

`loop_reduction` is valid at every real β. It bounds the loop by the T-th power
of the largest correlation of two parallel links in one slab, taken over all
values of the links in the other directions. At small β this correlation decays
by `WilsonSlabs.frozen_cluster`. No such decay is claimed at large β.
-/

set_option autoImplicit false

namespace Theory.WilsonAreaLaw
open Set MeasureTheory Real WilsonLocal WilsonTransfer WilsonResampling WilsonSlabs
noncomputable section

/-! ## The Wilson density at any coupling -/

section
variable {L : ℕ} [NeZero L] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N)

/-- The cost of one plaquette. -/
def price (β : ℝ) (p : Site L × Plane) : C(Link L → G,ℝ) :=
  ⟨fun x => β * (1 - R.trace ((grid (side L)).face p x)),by
    have c : Continuous ((grid (side L)).face (G := G) p) := by unfold Sides.face; fun_prop
    exact continuous_const.mul (continuous_const.sub (R.cont_trace.comp c))⟩

def gibbs (L : ℕ) [NeZero L] (β : ℝ) : C(Link L → G,ℝ) := WilsonResampling.density (price (L := L) R β)

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem gibbs_pos (β : ℝ) (x : Link L → G) : 0 < gibbs R L β x := exp_pos _

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem gibbs_eq (β : ℝ) (x : Link L → G) : gibbs R L β x = (grid (side L)).density R β x := by
  change exp (-(∑ p, β * (1 - R.trace ((grid (side L)).face p x)))) = exp (-β * _)
  rw [← Finset.mul_sum,neg_mul]

/-- The Wilson law is the normalized density, at every real β. -/
theorem law_mean (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) (f : C(Link L → G,ℝ)) :
    (∫ x, f x ∂law R ν L β) = mean (Measure.pi fun _ : Link L => ν) (gibbs R L β) f := by
  let μ := Measure.pi (fun _ : Link L => ν)
  let D := gibbs R L β
  let Z := ∫ y, D y ∂μ
  have i : Integrable D μ :=
    D.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have p : 0 < Z := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (gibbs_pos R β x).le) i).mpr
    rw [show Function.support D = univ from
      eq_univ_of_forall (fun x => (gibbs_pos R β x).ne'),measure_univ]
    exact one_pos
  have m : Measurable (fun x => ENNReal.ofReal (D x / Z)) :=
    (D.continuous.div_const Z).measurable.ennreal_ofReal
  have a (x) : 0 ≤ D x / Z := div_nonneg (gibbs_pos R β x).le p.le
  have e : law R ν L β = μ.withDensity (fun x => ENNReal.ofReal (D x / Z)) := by
    simp only [law,D,Z,μ,gibbs_eq]
  rw [e,integral_withDensity_eq_integral_toReal_smul m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (a _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rfl

end

/-! ## Slabs of parallel links -/

section
variable {L : ℕ} [NeZero L]

/-- Links in direction a which start at height t. -/
def slab (a : Axis) (t : ZMod L) : Set (Link L) := {e | e.2 = a ∧ e.1 a = t}

/-- All links in the other three directions. -/
def wall [Extra] (a : Axis) : Set (Link L) := {e | e.2 ≠ a}

omit [NeZero L] in
theorem slab_apart (a : Axis) {s t : ZMod L} (h : s ≠ t) : Disjoint (slab a s) (slab a t) :=
  Set.disjoint_left.mpr fun _ p q => h (p.2.symm.trans q.2)

omit [NeZero L] in
theorem wall_apart (a : Axis) (t : ZMod L) : Disjoint (wall a) (slab a t) :=
  Set.disjoint_left.mpr fun _ p q => p q.1

omit [NeZero L] in
theorem side_ne {i j : Axis} (h : i ≠ j) (x : Site L) : (x + side L j) i = x i := by
  simp [side,h]

omit [NeZero L] in
/-- A plaquette that meets a slab uses no link of any other slab. -/
theorem slab_near (a : Axis) (t : ZMod L) (p : Site L × Plane)
    (h : (((grid (side L)).links p : Set (Link L)) ∩ slab a t).Nonempty) :
    ((grid (side L)).links p : Set (Link L)) ⊆ slab a t ∪ wall a := by
  obtain ⟨y,⟨⟨i,j⟩,lt⟩⟩ := p
  have ij : i ≠ j := ne_of_lt lt
  have k (e : Link L) (he : e ∈ (grid (side L)).links (y,⟨⟨i,j⟩,lt⟩)) (ea : e.2 = a) : e.1 a = y a := by
    simp only [Sides.links,grid,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · rfl
    · subst ea; exact side_ne ij.symm y
    · subst ea; exact side_ne ij y
    · rfl
  obtain ⟨e,he,ea,et⟩ := h
  intro f hf
  by_cases fa : f.2 = a
  · exact Or.inl ⟨fa,(k f hf fa).trans ((k e he ea).symm.trans et)⟩
  exact Or.inr fa

variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype N] [DecidableEq N] (R : Colour G N)

omit [NeZero L] [IsTopologicalGroup G] [TopologicalSpace G] in
open scoped Classical in
/-- Multiplying every link of one slab by a central element fixes each face. -/
theorem face_centre (a : Axis) (t : ZMod L) {z : G} (hz : ∀ g, z*g = g*z)
    (p : Site L × Plane) (x : Link L → G) :
    (grid (side L)).face p (mask (slab a t) (fun _ => z) * x) = (grid (side L)).face p x := by
  obtain ⟨y,⟨⟨i,j⟩,lt⟩⟩ := p
  have ij : i ≠ j := ne_of_lt lt
  let w : G := if y a = t then z else 1
  have hw (g : G) : w*g = g*w := by
    simp only [w]
    split
    · exact hz g
    · simp
  have on (u : Site L) (h : u a = y a) :
      (mask (slab a t) (fun _ => z) * x) (u,a) = w * x (u,a) := by
    simp [mask,slab,w,h]
  have off (u : Site L) {k : Axis} (h : k ≠ a) :
      (mask (slab a t) (fun _ => z) * x) (u,k) = x (u,k) := by
    simp [mask,slab,h]
  simp only [Sides.face,grid]
  by_cases h : i = a
  · subst h
    rw [on y rfl,off _ ij.symm,on _ (side_ne ij y),off _ ij.symm]
    have q (g h k l : G) : w*g*(h*((w*k)⁻¹*l⁻¹)) = g*(h*(k⁻¹*l⁻¹)) := by
      have s : w*(h*((w*k)⁻¹*l⁻¹)) = h*(k⁻¹*l⁻¹) := by
        rw [← mul_assoc w h,hw h,mul_assoc h w,hw k,mul_inv_rev,mul_assoc w⁻¹,mul_inv_cancel_left]
      rw [hw g,mul_assoc g w,s]
    exact q _ _ _ _
  by_cases h' : j = a
  · subst h'
    rw [off _ ij,on _ (side_ne ij.symm y),off _ ij,on y rfl]
    have q (g h k l : G) : g * (w * h * (k⁻¹ * (w * l)⁻¹)) = g * (h * (k⁻¹ * l⁻¹)) := by
      rw [mul_inv_rev,mul_assoc w,hw]
      simp only [mul_assoc,inv_mul_cancel,mul_one]
    exact q _ _ _ _
  rw [off _ h,off _ h',off _ h,off _ h']

theorem gibbs_centre (β : ℝ) (a : Axis) (t : ZMod L) {z : G} (hz : ∀ g, z*g = g*z)
    (x : Link L → G) : gibbs R L β (mask (slab a t) (fun _ => z) * x) = gibbs R L β x := by
  change exp _ = exp _
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  change β * (1 - R.trace _) = β * (1 - R.trace _)
  rw [face_centre a t hz]

end

/-! ## Lattice paths and rectangles -/

section
variable [Extra]
variable {L : ℕ} {G : Type} [Group G]

/-- The product of n successive links in direction a, starting at y. -/
def path (a : Axis) (y : Site L) : ℕ → (Link L → G) → G
  | 0, _ => 1
  | n+1, x => path a y n x * x (y + n • side L a,a)

/-- The holonomy around a rectangle with T links in direction a and r links
in direction j. It starts at y and first runs along a. -/
def loop (a j : Axis) (y : Site L) (r T : ℕ) (x : Link L → G) : G :=
  path a y T x * path j (y + T • side L a) r x * (path a (y + r • side L j) T x)⁻¹ * (path j y r x)⁻¹

theorem loop_face (p : Site L × Plane) (x : Link L → G) :
    loop p.2.val.1 p.2.val.2 p.1 1 1 x = (grid (side L)).face p x := by
  simp only [loop,path,Sides.face,grid,zero_smul,one_smul,add_zero,one_mul,mul_assoc]

variable [TopologicalSpace G] {n : Type} [Fintype n] [DecidableEq n] (σ : RealColour G n)

/-- The link matrices along a path. -/
def steps (a : Axis) (y : Site L) (m : ℕ) : Matrix n n C(Link L → G,ℝ) :=
  Matrix.of fun k l => σ.entry (y + m • side L a,a) k l

theorem steps_path (a : Axis) (y : Site L) (T : ℕ) (x : Link L → G) (k l : n) :
    ordered (steps σ a y) T k l x = σ.ρ (path a y T x) k l := by
  induction T generalizing k l with
  | zero =>
    simp only [ordered,path,map_one,Matrix.one_apply]
    split <;> rfl
  | succ T ih =>
    simp only [ordered,path,map_mul,Matrix.mul_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ih]
    rfl

theorem steps_uses {a j : Axis} (h : j ≠ a) (y : Site L) (T : ℕ) (k l : n) :
    Uses (wall a) (ordered (steps σ j y) T k l) :=
  ordered_uses T (fun _ _ k l => σ.entry_uses (show (_,j) ∈ wall a from h) k l) k l

theorem steps_le (a : Axis) (y : Site L) (T : ℕ) (k l : n) (x : Link L → G) :
    |ordered (steps σ a y) T k l x| ≤ 1 := by
  rw [steps_path]
  exact σ.entry_le _ k l

/-- The real trace of the holonomy as a continuous function. -/
def reading (a j : Axis) (y : Site L) (r T : ℕ) : C(Link L → G,ℝ) :=
  ∑ p : n × n, ∑ q : n × n,
    ordered (fun m => Matrix.kronecker (steps σ a y m) (steps σ a (y + r • side L j) m)) T p q *
      (ordered (steps σ j (y + T • side L a)) r q.1 q.2 * ordered (steps σ j y) r p.1 p.2)

theorem reading_eq (a j : Axis) (y : Site L) (r T : ℕ) (x : Link L → G) :
    reading σ a j y r T x = (σ.ρ (loop a j y r T x)).trace := by
  have e := ordered_kronecker (steps σ a y) (steps σ a (y + r • side L j)) T
  rw [loop,σ.trace_loop,reading,e]
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,steps_path]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  change ordered (steps σ a y) T p.1 q.1 x *
    ordered (steps σ a (y + r • side L j)) T p.2 q.2 x * _ = _
  rw [steps_path,steps_path]

end

/-! ## Reduction to one slab -/

section
variable {L : ℕ} [NeZero L] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- At height t the correlation of the links in direction a over u and v,
conditioned on arbitrary values of all links outside the slab. -/
def slabPair (β : ℝ) (a : Axis) (u v : Site L) (k l k' l' : N ⊕ N) (x : Link L → G) : ℝ :=
  resample (Measure.pi fun _ : Link L => ν) (gibbs R L β) (gibbs_pos R β) (slab a (u a))
    ((real R).entry (u,a) k l * (real R).entry (v,a) k' l') x

variable [Nonempty N]

/-- If the correlation of two parallel links at distance r in one slab is at most c for
all backgrounds, every r by T loop has mean at most 8 N³ (4 N² c)ᵀ. This holds for all β. -/
theorem loop_reduction (β : ℝ) {a j : Axis} (h : j ≠ a) (y : Site L) (r T : ℕ) (hT : T ≤ L)
    {c : ℝ} (small : ∀ m < T, ∀ k l k' l' x,
      |slabPair R ν β a (y + m • side L a) (y + r • side L j + m • side L a) k l k' l' x| ≤ c) :
    |∫ x, R.trace (loop a j y r T x) ∂law R ν L β| ≤
      8 * (Fintype.card N : ℝ)^3 * (4 * (Fintype.card N : ℝ)^2 * c)^T := by
  let σ := real R
  let μ := Measure.pi fun _ : Link L => ν
  let D := gibbs R L β
  have hd : ∀ x, 0 < D x := gibbs_pos R β
  have : μ.IsMulRightInvariant := haar_right μ
  let y' := y + r • side L j
  let A (m : ℕ) := slab (L := L) a (y a + m)
  let K (m : ℕ) := Matrix.kronecker (steps σ a y m) (steps σ a y' m)
  have h1 (m : ℕ) : (y + m • side L a) a = y a + m := by simp [side]
  have h2 (m : ℕ) : (y' + m • side L a) a = y a + m := by
    simp [y',side,h.symm]
  have own (m : ℕ) (p q) : Uses (A m) (K m p q) :=
    uses_mul (σ.entry_uses (show (_,a) ∈ slab a _ from ⟨rfl,h1 m⟩) p.1 q.1)
      (σ.entry_uses (show (_,a) ∈ slab a _ from ⟨rfl,h2 m⟩) p.2 q.2)
  have loc (m : ℕ) : LocalRatio D (A m) (A m ∪ wall a) :=
    density_ratio (s := fun p => ((grid (side L)).links p : Set (Link L)))
      (fun p x w e => by
        change β * (1 - R.trace _) = β * (1 - R.trace _)
        congr 3
        unfold Sides.face
        rw [e (show (grid (side L)).a p ∈ _ by simp [Sides.links]),
          e (show (grid (side L)).b p ∈ _ by simp [Sides.links]),
          e (show (grid (side L)).c p ∈ _ by simp [Sides.links]),
          e (show (grid (side L)).d p ∈ _ by simp [Sides.links])])
      (fun p => slab_near a _ p)
  have res (m : ℕ) (p q) : Uses (wall a) (resample μ D hd (A m) (K m p q)) := by
    refine (uses_inter (resample_local μ D hd subset_union_left (loc m) (own m p q))
      (resample_outside μ D hd (A m) (K m p q))).mono ?_
    rintro e ⟨e1|e1,e2⟩
    · exact absurd e1 e2
    exact e1
  have apart (m) (hm : m < T) (n) (hn : n < T) (ne : m ≠ n) : Disjoint (A m) (A n) := by
    refine slab_apart a fun e => ne ?_
    have b := congrArg ZMod.val (add_left_cancel e)
    rwa [ZMod.val_cast_of_lt (hm.trans_le hT),ZMod.val_cast_of_lt (hn.trans_le hT)] at b
  have bound := product_bound μ D hd (A := A) (B := wall a) (K := K) (T := T) (c := c) apart
    (fun m _ => wall_apart a _) (fun m _ => own m) (fun m _ => res m)
    (fun m hm p q x => by
      have e := small m hm p.1 q.1 p.2 q.2 x
      simp only [slabPair,h1] at e
      exact e)
    (S := Matrix.of fun p q => ordered (steps σ j (y + T • side L a)) r q.1 q.2 *
      ordered (steps σ j y) r p.1 p.2)
    (fun p q => uses_mul (steps_uses σ h _ r _ _) (steps_uses σ h _ r _ _))
    (fun p q x => by
      change |ordered (steps σ j (y + T • side L a)) r q.1 q.2 x * ordered (steps σ j y) r p.1 p.2 x| ≤ 1
      rw [abs_mul]
      exact mul_le_one₀ (steps_le σ j _ r _ _ x) (abs_nonneg _) (steps_le σ j _ r _ _ x))
  have n0 : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  let f : C(Link L → G,ℝ) := (2 * (Fintype.card N : ℝ))⁻¹ • reading σ a j y r T
  have ef (x) : R.trace (loop a j y r T x) = f x := by
    rw [real_trace]
    change _ = (2 * (Fintype.card N : ℝ))⁻¹ * reading σ a j y r T x
    rw [reading_eq,div_eq_inv_mul]
  simp only [ef]
  rw [law_mean,map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity)]
  have card : (Fintype.card ((N ⊕ N) × (N ⊕ N)) : ℝ) = 4 * (Fintype.card N : ℝ)^2 := by
    simp only [Fintype.card_prod,Fintype.card_sum,Nat.cast_mul,Nat.cast_add]
    ring
  rw [card] at bound
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq ?_
  field_simp
  ring

/-! ## Small β -/

/-- Distance in direction j from a given coordinate, around the period. -/
def gap (j : Axis) (s : ZMod L) (e : Link L) := circle (e.1 j - s)

omit [NeZero L] in
theorem gap_slow (j : Axis) (s : ZMod L) [NeZero L] (p : Site L × Plane) (e : Link L)
    (he : e ∈ (grid (side L)).links p) (f : Link L) (hf : f ∈ (grid (side L)).links p) :
    gap j s e ≤ gap j s f + 1 := by
  have a (k : Axis) : (p.1 + side L k) j = p.1 j ∨ (p.1 + side L k) j = p.1 j + 1 := by
    by_cases h : j = k
    · right; simp [side,← h]
    left; simp [side,h]
  have b (e : Link L) (h : e ∈ (grid (side L)).links p) :
      gap j s e = circle (p.1 j - s) ∨ gap j s e = circle (p.1 j - s + 1) := by
    have r : e.1 j = p.1 j ∨ e.1 j = p.1 j + 1 := by
      simp only [Sides.links,grid,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact a _
      · exact a _
      · exact Or.inl rfl
    refine r.imp (fun e => ?_) (fun e => ?_)
    · rw [gap,e]
    · rw [gap,e,add_sub_right_comm]
  have w := circle_step (p.1 j - s)
  have x := b e he
  have y := b f hf
  omega

variable {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)

include hb hs in
/-- In one slab two parallel links at distance r have correlation at most 8·2⁻ʳ, for all
values of the links outside the slab. The central element removes the disconnected part. -/
theorem slab_decay {z : G} (hz : ∀ g, z*g = g*z) (hu : IsUnit (1 - R.ρ z))
    (a j : Axis) (u : Site L) (r : ℕ) (hr : 2*r ≤ L) (k l k' l' : N ⊕ N)
    (x : Link L → G) :
    |slabPair R ν β a u (u + r • side L j) k l k' l' x| ≤ 8 * (1/2 : ℝ)^r := by
  let σ := real R
  let μ := Measure.pi fun _ : Link L => ν
  have : μ.IsMulRightInvariant := haar_right μ
  let A := (grid (side L)).wilson R (six (side L)) hb hs
  have e : full A = gibbs R L β := rfl
  let v := u + r • side L j
  have rl : r < L := by have := NeZero.pos L; omega
  have g0 : gap j (u j) (u,a) = 0 := by simp [gap,circle]
  have gr : gap j (u j) (v,a) = r := by
    have s : v j - u j = (r : ZMod L) := by simp [v,side]
    change circle (v j - u j) = r
    rw [s,circle,ZMod.val_cast_of_lt rl]
    omega
  have c := frozen_cluster μ A (slab a (u a)) x (gap j (u j)) (gap_slow j (u j))
    (σ.entry (u,a) k l) (σ.entry (v,a) k' l') zero_le_one zero_le_one
    (fun y => σ.entry_le _ _ _) (fun y => σ.entry_le _ _ _)
    (fun i hi y w q => σ.entry_uses (A := {(u,a)}) rfl k l y w fun f hf => by
      have ff : f = (u,a) := hf
      subst ff
      exact q _ fun t => hi (t ▸ g0))
    {(v,a)}
    (fun i hi y w q => σ.entry_uses (A := {(v,a)}) rfl k' l' y w fun f hf => by
      have ff : f = (v,a) := hf
      subst ff
      exact q _ fun t => hi (t ▸ Finset.mem_singleton_self _))
    r (fun i hi => by rw [Finset.mem_singleton.mp hi,gr])
  have zero := centre_zero μ (gibbs R L β) (gibbs_pos R β) σ (S := slab a (u a))
    (gibbs_centre R β a (u a) hz) (real_unit R hu) (e := (u,a)) ⟨rfl,rfl⟩ k l x
  have c' : |resample μ (gibbs R L β) (gibbs_pos R β) (slab a (u a))
        (σ.entry (u,a) k l * σ.entry (v,a) k' l') x -
      resample μ (gibbs R L β) (gibbs_pos R β) (slab a (u a)) (σ.entry (u,a) k l) x *
      resample μ (gibbs R L β) (gibbs_pos R β) (slab a (u a)) (σ.entry (v,a) k' l') x| ≤ _ := c
  rw [zero,zero_mul,sub_zero,Finset.card_singleton,Nat.cast_one,mul_one,mul_one,mul_one] at c'
  exact c'

include hb hs in
/-- **Area law.** Every rectangular Wilson loop with sides r ≤ L/2 and T ≤ L, in any
coordinate plane and at any position, has mean at most 8 N³ (32 N² 2⁻ʳ)ᵀ. -/
theorem area_law {z : G} (hz : ∀ g, z*g = g*z) (hu : IsUnit (1 - R.ρ z))
    {a j : Axis} (h : j ≠ a) (y : Site L) (r T : ℕ) (hr : 2*r ≤ L) (hT : T ≤ L) :
    |∫ x, R.trace (loop a j y r T x) ∂law R ν L β| ≤
      8 * (Fintype.card N : ℝ)^3 * (32 * (Fintype.card N : ℝ)^2 * (1/2 : ℝ)^r)^T := by
  refine (loop_reduction R ν β h y r T hT (c := 8 * (1/2 : ℝ)^r) fun m _ k l k' l' x => ?_).trans_eq
    (by ring)
  have e : y + r • side L j + m • side L a = y + m • side L a + r • side L j := by abel
  rw [e]
  exact slab_decay R ν hb hs hz hu a j _ r hr k l k' l' x

include hb hs in
/-- The same bound with the area displayed. The perimeter factor does not depend on
the coupling or the volume, and the decay rate per unit area is log 2. -/
theorem area_perimeter {z : G} (hz : ∀ g, z*g = g*z) (hu : IsUnit (1 - R.ρ z))
    {a j : Axis} (h : j ≠ a) (y : Site L) (r T : ℕ) (hr : 2*r ≤ L) (hT : T ≤ L) :
    |∫ x, R.trace (loop a j y r T x) ∂law R ν L β| ≤
      8 * (Fintype.card N : ℝ)^3 * (32 * (Fintype.card N : ℝ)^2)^T * exp (-log 2 * (r*T : ℕ)) := by
  refine (area_law R ν hb hs hz hu h y r T hr hT).trans_eq ?_
  have e : exp (-log 2 * (r*T : ℕ)) = ((1/2 : ℝ)^r)^T := by
    rw [mul_comm,exp_nat_mul,exp_neg,exp_log two_pos,← pow_mul,one_div]
  rw [e,mul_pow]
  ring

include hb hs in
/-- **Linear lower bound on the static energy.** If the loop is positive, its decay rate in T
is at least r log 2 − log(32 N²), up to a constant divided by T. -/
theorem static_energy {z : G} (hz : ∀ g, z*g = g*z) (hu : IsUnit (1 - R.ρ z))
    {a j : Axis} (h : j ≠ a) (y : Site L) (r T : ℕ) (hr : 2*r ≤ L) (hT : T ≤ L) (t0 : 0 < T)
    (pos : 0 < ∫ x, R.trace (loop a j y r T x) ∂law R ν L β) :
    r * log 2 - log (32 * (Fintype.card N : ℝ)^2) - log (8 * (Fintype.card N : ℝ)^3) / T ≤
      -log (∫ x, R.trace (loop a j y r T x) ∂law R ν L β) / T := by
  have n0 : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have t1 : 0 < (T : ℝ) := by exact_mod_cast t0
  have b := log_le_log pos ((le_abs_self _).trans (area_law R ν hb hs hz hu h y r T hr hT))
  have k0 : 32 * (Fintype.card N : ℝ)^2 ≠ 0 := by positivity
  have p0 : (1/2 : ℝ)^r ≠ 0 := by positivity
  have c0 : 8 * (Fintype.card N : ℝ)^3 ≠ 0 := by positivity
  rw [log_mul c0 (pow_ne_zero _ (mul_ne_zero k0 p0)),log_pow,log_mul k0 p0,log_pow,
    one_div,log_inv] at b
  rw [le_div_iff₀ t1,sub_mul,div_mul_cancel₀ _ t1.ne']
  linarith only [b]

end
end
end Theory.WilsonAreaLaw
