import math.WilsonLoopBound
import math.LogarithmicCutoff

/-!
# A logarithm in the upper bound for Wilson loops in three dimensions

In dimension 3 the time links of one step form a square lattice. Here all of them within the
distance K of the loop move, with speeds given by the logarithmic cutoff of
`math.LogarithmicCutoff`. The directions are carried along a comb in the next time slice: from the
corner of a square along the direction 1, and then along the direction 2 (`stem`).

In the direction 2 the frames agree with the links. In the direction 1 they differ from them by a
loop which has one link in the direction 1 (`upper_first`), and such a loop is close to one. So the
second derivative of the action is at most a constant divided by the harmonic number H_K, and

  (C/N) l T H_K W² ≤ 196 (1 - W²)   when 8 l K⁴ ≤ 1 and K ≤ r (`plane`).
-/

set_option autoImplicit false

namespace Theory.WilsonPlaneFrames
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonTension Theory.WilsonGenerators Theory.WilsonResponse Theory.WilsonLoopBound
open Theory.LogarithmicCutoff
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## The sites of one time slice -/

section
variable [Extra]

theorem natural_steps (n : ℕ) (a b : Axis) :
    (n • unit a : Axis → ℤ) b = if b = a then (n:ℤ) else 0 := by
  by_cases h : b = a <;> simp [unit,h]

theorem integer_steps (n : ℤ) (a b : Axis) :
    (n • unit a : Axis → ℤ) b = if b = a then n else 0 := by
  by_cases h : b = a <;> simp [unit,h]

theorem unit_at (a b : Axis) : unit a b = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [unit,h]

theorem three_axes (dim : Extra.D = 0) (i : Axis) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h := i.isLt
  have a : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases a with a | a | a
  · exact Or.inl (Fin.ext a)
  · refine Or.inr (Or.inl (Fin.ext (a.trans ?_)))
    exact (Nat.mod_eq_of_lt (by omega)).symm
  refine Or.inr (Or.inr (Fin.ext (a.trans ?_)))
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- The site with the coordinates u and v in the slice j. -/
def site (j : ℕ) (u v : ℤ) : Axis → ℤ := j • unit 0 + u • unit 1 + v • unit 2

theorem site_zero (j : ℕ) (u v : ℤ) : site j u v 0 = j := by
  simp only [site,Pi.add_apply,natural_steps,integer_steps,ite_eq_right axis10.symm,ite_eq_right axis20.symm,
    ite_true,add_zero]

theorem site_one (j : ℕ) (u v : ℤ) : site j u v 1 = u := by
  simp only [site,Pi.add_apply,natural_steps,integer_steps,ite_eq_right axis10,ite_eq_right axis21.symm,
    ite_true,add_zero,zero_add]

theorem site_two (j : ℕ) (u v : ℤ) : site j u v 2 = v := by
  simp only [site,Pi.add_apply,natural_steps,integer_steps,ite_eq_right axis20,ite_eq_right axis21,ite_true,
    zero_add]

theorem site_eq (dim : Extra.D = 0) {j : ℕ} {y : Axis → ℤ} (h : y 0 = j) :
    y = site j (y 1) (y 2) := by
  funext i
  rcases three_axes dim i with rfl | rfl | rfl
  · rw [site_zero,h]
  · rw [site_one]
  rw [site_two]

theorem site_first (j : ℕ) (u v : ℤ) : site j u v + unit 1 = site j (u+1) v := by
  simp only [site,add_smul,one_smul]
  abel

theorem site_second (j : ℕ) (u v : ℤ) : site j u v + unit 2 = site j u (v+1) := by
  simp only [site,add_smul,one_smul]
  abel

theorem site_next (j : ℕ) (u v : ℤ) : site j u v + unit 0 = site (j+1) u v := by
  simp only [site,add_smul,one_smul]
  abel

theorem site_center (j : ℕ) : site j 0 0 = j • unit 0 := by simp [site]

/-- The plane of the time and the direction 1. -/
def firstPlane : Plane := ⟨(0,1),Fin.pos_of_ne_zero axis10⟩

/-- The plane of the time and the direction 2. -/
def secondPlane : Plane := ⟨(0,2),Fin.pos_of_ne_zero axis20⟩

theorem planes_ne : firstPlane ≠ secondPlane := fun h =>
  axis21.symm (congrArg (fun p : Plane => p.val.2) h)

theorem time_plane (dim : Extra.D = 0) {q : Plane} (h : q.val.1 = 0) :
    q = firstPlane ∨ q = secondPlane := by
  have lt := q.property
  rcases three_axes dim q.val.2 with e | e | e
  · rw [h,e] at lt
    exact absurd lt (lt_irrefl _)
  · exact Or.inl (Subtype.ext (Prod.ext h e))
  exact Or.inr (Subtype.ext (Prod.ext h e))

/-- The time links which move. -/
def movers (K j : ℕ) : Finset Cell :=
  (Finset.Icc (1-(K:ℤ)) (K-1) ×ˢ Finset.Icc (1-(K:ℤ)) (K-1)).image
    fun q => (site j q.1 q.2,(0:Axis))

/-- The sites of a square in the slice j. -/
def square (K j : ℕ) : Finset (Axis → ℤ) :=
  (Finset.Icc (-(K:ℤ)) K ×ˢ Finset.Icc (-(K:ℤ)) K).image fun q => site j q.1 q.2

/-- The plaquettes which stand on the square. -/
def standing (K j : ℕ) : Finset ((Axis → ℤ) × Plane) := square K j ×ˢ {firstPlane,secondPlane}

/-- The speed of the time link at a site. -/
def speed (K : ℕ) (y : Axis → ℤ) : ℝ := cone K (y 1) (y 2)

theorem speed_site (K j : ℕ) (u v : ℤ) : speed K (site j u v) = cone K u v := by
  rw [speed,site_one,site_two]

theorem movers_support (dim : Extra.D = 0) {K : ℕ} (hK : 1 ≤ K) (j : ℕ) :
    Support j (speed K) (movers K j) where
  base e he := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨rfl,site_zero _ _ _⟩
  rest y hy ne := by
    refine cone_far hK ?_
    by_contra h
    push Not at h
    refine ne (Finset.mem_image.mpr ⟨(y 1,y 2),?_,by rw [← site_eq dim hy]⟩)
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    dsimp only
    omega

theorem standing_stands {K j : ℕ} {p : (Axis → ℤ) × Plane} (h : p ∈ standing K j) :
    Stands j p := by
  obtain ⟨a,b⟩ := Finset.mem_product.mp h
  obtain ⟨q,_,e⟩ := Finset.mem_image.mp a
  refine ⟨?_,by rw [← e,site_zero]⟩
  rcases Finset.mem_insert.mp b with b | b
  · rw [b]
    rfl
  rw [Finset.mem_singleton.mp b]
  rfl

theorem movers_around (dim : Extra.D = 0) (K j : ℕ) :
    ∀ e ∈ movers K j, around unit e ⊆ standing K j := by
  intro e he p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc] at hq
  obtain ⟨st,k⟩ := around_stands (site_zero j q.1 q.2) hp
  have pl := time_plane dim st.1
  refine Finset.mem_product.mpr ⟨?_,by
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact pl⟩
  have e := site_eq dim st.2
  refine Finset.mem_image.mpr ⟨(p.1 1,p.1 2),?_,e.symm⟩
  have bound : (p.1 1 = q.1 ∨ p.1 1 = q.1 - 1) ∧ (p.1 2 = q.2 ∨ p.1 2 = q.2 - 1) := by
    rcases k with k | k
    · rw [k,site_one,site_two]
      exact ⟨Or.inl rfl,Or.inl rfl⟩
    have a := congrFun k 1
    have b := congrFun k 2
    rw [Pi.add_apply,site_one,unit_at] at a
    rw [Pi.add_apply,site_two,unit_at] at b
    split_ifs at a b <;> omega
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  dsimp only
  omega

/-- A sum over the plaquettes on the square. -/
theorem sum_standing (K j : ℕ) (f : (Axis → ℤ) × Plane → ℝ) :
    ∑ p ∈ standing K j, f p = ∑ u ∈ Finset.Icc (-(K:ℤ)) K, ∑ v ∈ Finset.Icc (-(K:ℤ)) K,
      (f (site j u v,firstPlane) + f (site j u v,secondPlane)) := by
  rw [standing,Finset.sum_product,square,Finset.sum_image,Finset.sum_product]
  · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_pair planes_ne
  intro q _ q' _ h
  have a := congrFun h 1
  have b := congrFun h 2
  simp only [site_one,site_two] at a b
  exact Prod.ext a b

end

/-! ## The comb in the next slice -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- The corner of the comb, in the slice after the step j. -/
def corner (K j : ℕ) : Axis → ℤ := site (j+1) (-K) (-K)

/-- The number of links from the corner to the coordinate u. -/
def count (K : ℕ) (u : ℤ) : ℕ := (u + K).toNat

/-- The transport from the corner to the site above y. -/
def stem (K j : ℕ) (y : Axis → ℤ) (x : Cell → G) : G :=
  path 1 (corner K j) (count K (y 1)) x *
    path 2 (corner K j + count K (y 1) • unit 1) (count K (y 2)) x

/-- The frames of the step j for a loop with T links in the time direction. -/
def combs (K T j : ℕ) (x : Cell → G) (y : Axis → ℤ) : G :=
  (path 0 ((j+1) • unit 0) (T - (j+1)) x)⁻¹ * (stem K j (j • unit 0) x)⁻¹ * stem K j y x

theorem corner_reach (K j : ℕ) {u v : ℤ} (hu : -(K:ℤ) ≤ u) (hv : -(K:ℤ) ≤ v) :
    corner K j + count K u • unit 1 + count K v • unit 2 = site (j+1) u v := by
  have a : ((count K u : ℕ) : ℤ) = u + K := Int.toNat_of_nonneg (by omega)
  have b : ((count K v : ℕ) : ℤ) = v + K := Int.toNat_of_nonneg (by omega)
  rw [corner,site,site,← natCast_zsmul (unit 1),← natCast_zsmul (unit 2),a,b]
  simp only [add_smul,neg_smul]
  abel

omit [Extra] in
theorem count_succ (K : ℕ) {u : ℤ} (hu : -(K:ℤ) ≤ u) : count K (u+1) = count K u + 1 := by
  unfold count
  omega

/-- In the direction 2 the frames agree with the links. -/
theorem stem_second (K j : ℕ) {u v : ℤ} (hu : -(K:ℤ) ≤ u) (hv : -(K:ℤ) ≤ v) (x : Cell → G) :
    stem K j (site j u (v+1)) x = stem K j (site j u v) x * x (site (j+1) u v,2) := by
  rw [stem,stem,site_one,site_one,site_two,site_two,count_succ K hv,path,corner_reach K j hu hv,
    mul_assoc]

/-- In the direction 1 they differ from the links by a loop which is one link wide. -/
theorem stem_first (K j : ℕ) {u v : ℤ} (hu : -(K:ℤ) ≤ u) (hv : -(K:ℤ) ≤ v) (x : Cell → G) :
    stem K j (site j u v) x * x (site (j+1) u v,1) * (stem K j (site j (u+1) v) x)⁻¹ =
      path 1 (corner K j) (count K u) x *
        loop 2 1 (corner K j + count K u • unit 1) 1 (count K v) x *
          (path 1 (corner K j) (count K u) x)⁻¹ := by
  rw [stem,stem,site_one,site_one,site_two,site_two,count_succ K hu,path,loop,path_one,path_one,
    corner_reach K j hu hv,add_smul,one_smul,add_assoc]
  group

variable [TopologicalSpace G]

theorem combs_frames [IsTopologicalGroup G] (K T j : ℕ) :
    Frames j (combs (G := G) K T j) where
  cont y := by
    unfold combs stem
    exact ((path_cont _ _ _).inv.mul ((path_cont _ _ _).mul (path_cont _ _ _)).inv).mul
      ((path_cont _ _ _).mul (path_cont _ _ _))
  later x x' h := by
    have a (v : Axis → ℤ) (n : ℕ) : path 1 v n x = path 1 v n x' :=
      path_local fun k _ => h _ fun e => absurd e axis10
    have b (v : Axis → ℤ) (n : ℕ) : path 2 v n x = path 2 v n x' :=
      path_local fun k _ => h _ fun e => absurd e axis20
    have c := congrFun ((rest_frames (G := G) T j).later x x' h) 0
    funext y
    simp only [combs,stem,a,b,c]

variable {N : Type} [Fintype N] [DecidableEq N] (R : Colour G N)

omit [TopologicalSpace G] in
theorem upper_second (K T j : ℕ) {u v : ℤ} (hu : -(K:ℤ) ≤ u) (hv : -(K:ℤ) ≤ v)
    (x : Cell → G) : upper (combs K T j) (site j u v,secondPlane) x = 1 := by
  have e : site j u v + unit 2 = site j u (v+1) := site_second j u v
  change combs K T j x (site j u v) * x (site j u v + unit 0,2) *
    (combs K T j x (site j u v + unit 2))⁻¹ = 1
  rw [e,site_next,combs,combs,stem_second K j hu hv]
  group

theorem upper_first (K T j : ℕ) {u v : ℤ} (hu : -(K:ℤ) ≤ u) (hv : -(K:ℤ) ≤ v) (x : Cell → G) :
    R.trace (upper (combs K T j) (site j u v,firstPlane) x) =
      R.trace (loop 2 1 (corner K j + count K u • unit 1) 1 (count K v) x) := by
  have e : site j u v + unit 1 = site j (u+1) v := site_first j u v
  have s := stem_first K j hu hv x
  set c := (path 0 ((j+1) • unit 0) (T - (j+1)) x)⁻¹ * (stem K j (j • unit 0) x)⁻¹ with hc
  set d := path 1 (corner K j) (count K u) x with hd
  have k : upper (combs K T j) (site j u v,firstPlane) x =
      c * d * loop 2 1 (corner K j + count K u • unit 1) 1 (count K v) x * (c * d)⁻¹ := by
    change combs K T j x (site j u v) * x (site j u v + unit 0,1) *
      (combs K T j x (site j u v + unit 1))⁻¹ = _
    rw [e,site_next,combs,combs,← hc]
    calc _ = c * (stem K j (site j u v) x * x (site (j+1) u v,1) *
          (stem K j (site j (u+1) v) x)⁻¹) * c⁻¹ := by group
      _ = _ := by
        rw [s]
        group
  rw [k,R.invariant]

end

/-! ## The bound -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N]
  [DecidableEq N] [Nonempty N] {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [T2Space G] in
omit [Group G] [IsTopologicalGroup G] in
theorem mean_three [IsProbabilityMeasure P] {f f' : (Cell → G) → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (A B D : ℝ) : ∫ x, (A + B * f x + D * f' x) ∂P =
      A + B * ∫ x, f x ∂P + D * ∫ x, f' x ∂P := by
  have i : Integrable (fun x => B * f x) P := real_int (by fun_prop)
  have i' : Integrable (fun x => D * f' x) P := real_int (by fun_prop)
  have k : Integrable (fun x => A + B * f x) P := real_int (by fun_prop)
  rw [integral_add k i',integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul]

/-- The mean loss of a plaquette. -/
theorem face_loss (h : Limit R ν β P) (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1)
    (p : (Axis → ℤ) × Plane) : ∫ x, (1 - R.trace ((grid unit).face p x)) ∂P ≤
      Real.exp 1 * ((Fintype.card N : ℝ)^2/β) := by
  have := h.prob
  have e (x : Cell → G) : (grid unit).face p x = loop p.2.val.1 p.2.val.2 p.1 1 1 x := by
    simp only [Sides.face,grid,loop,path_one,one_smul]
    group
  simp only [e]
  rw [integral_sub (integrable_const _) (real_int (loop_trace_cont _ _ _ _ _)),integral_const,
    probReal_univ,one_smul,h.any_loop p.2.property.ne']
  have k := lack_one h hb 1 (by simpa using small)
  rw [lack] at k
  simpa using k

/-- The mean loss of a loop which is one link wide. -/
theorem thin_loss (h : Limit R ν β P) (hb : 0 < β) {n : ℕ} (y : Axis → ℤ)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) * n ≤ 1) :
    ∫ x, (1 - R.trace (loop 2 1 y 1 n x)) ∂P ≤
      Real.exp 1 * ((Fintype.card N : ℝ)^2/β) * n := by
  have := h.prob
  rw [integral_sub (integrable_const _) (real_int (loop_trace_cont _ _ _ _ _)),integral_const,
    probReal_univ,one_smul,h.any_loop axis21.symm,h.mean_symm]
  exact lack_one h hb n small

/-- **A logarithm in dimension 3.** -/
theorem plane (dim : Extra.D = 0) (g : Generators R K C) (hC : 0 < C) (h : Limit R ν β P)
    (hb : 0 < β) {M r : ℕ} (hM : 1 ≤ M) (hr : M ≤ r)
    (small : 8 * ((Fintype.card N : ℝ)^2/β) * M^4 ≤ 1) (T : ℕ) :
    C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) * (T * mean R P r T)^2 ≤
      T * (196 / level M) * (1 - mean R P r T^2) := by
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set l := (Fintype.card N : ℝ)^2/β with hl
  have l0 : 0 < l := by positivity
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have lev := one_le_level hM
  have cR := R.cont_trace
  -- the smallness conditions for the two kinds of loops
  have p4 : (M:ℝ) ≤ (M:ℝ)^4 := by
    calc (M:ℝ) = (M:ℝ)^1 := (pow_one _).symm
      _ ≤ (M:ℝ)^4 := pow_le_pow_right₀ M1 (by norm_num)
  have s2 : 8 * l * M ≤ 1 :=
    (mul_le_mul_of_nonneg_left p4 (by positivity)).trans small
  have s1 : 4 * l ≤ 1 := by nlinarith only [s2,M1,l0]
  have e0 := Real.exp_pos 1
  have e3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have k := response g h hb hC (r := r) (T := T) (V := combs M T) (a := fun _ => speed M)
    (S := movers M) (B := standing M) (J := fun _ => 196 / level M)
    (fun j _ => combs_frames M T j) (fun j _ => movers_support dim hM j)
    (fun j _ => movers_around dim M j) (fun j _ p hp => standing_stands hp)
    (fun j hj => ⟨hj,fun x => by simp only [combs,inv_mul_cancel_right],by
      rw [← site_center,speed_site,cone_zero],by
      have e : (r • unit 1 + j • unit 0 : Axis → ℤ) = site j r 0 := by
        rw [site,zero_smul,add_zero,natCast_zsmul,add_comm]
      rw [e,speed_site]
      exact cone_far hM (Or.inl (by simpa using hr))⟩)
    (fun _ _ => by positivity) fun j _ => ?_
  · simpa using k
  -- the second derivatives of one step
  let q (p : (Axis → ℤ) × Plane) (x : Cell → G) : ℝ :=
    3 * (speed M p.1 - speed M (p.1 + unit p.2.val.2))^2 +
      24 * speed M (p.1 + unit p.2.val.2)^2 * (1 - R.trace (upper (combs M T j) p x)) +
        4 * speed M p.1^2 * (1 - R.trace (upper (combs M T j) p x * lower (combs M T j) p x))
  have cu (p) := cR.comp (upper_cont (combs_frames (G := G) M T j) p)
  have cul (p) := cR.comp ((upper_cont (combs_frames (G := G) M T j) p).mul
    (lower_cont (combs_frames (G := G) M T j) p))
  have cq (p) : Continuous (q p) := by
    have := cu p
    have := cul p
    simp only [Function.comp_def] at *
    fun_prop
  refine (bend_sum g h hb (combs_frames M T j) cq fun p _ x => g.bend_le _ _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_standing]
  -- the mean over one plaquette
  have mean3 (p : (Axis → ℤ) × Plane) (st : Stands j p) : ∫ x, q p x ∂P =
      3 * (speed M p.1 - speed M (p.1 + unit p.2.val.2))^2 +
        24 * speed M (p.1 + unit p.2.val.2)^2 *
          ∫ x, (1 - R.trace (upper (combs M T j) p x)) ∂P +
            4 * speed M p.1^2 * ∫ x, (1 - R.trace ((grid unit).face p x)) ∂P := by
    have f (x : Cell → G) : R.trace ((grid unit).face p x) =
        R.trace (upper (combs M T j) p x * lower (combs M T j) p x) := by
      rw [face_split (combs M T j) st,R.invariant]
    simp only [q,f]
    exact mean_three (f := fun x => 1 - R.trace (upper (combs M T j) p x))
      (f' := fun x => 1 - R.trace (upper (combs M T j) p x * lower (combs M T j) p x))
      (continuous_const.sub (cu p)) (continuous_const.sub (cul p)) _ _ _
  have sq1 (u v : ℤ) : 0 ≤ cone M u v^2 ∧ cone M u v^2 ≤ 1 := by
    obtain ⟨a,b⟩ := cone_range hM u v
    exact ⟨sq_nonneg _,pow_le_one₀ a b⟩
  have each (u v : ℤ) (hu : u ∈ Finset.Icc (-(M:ℤ)) M) (hv : v ∈ Finset.Icc (-(M:ℤ)) M) :
      ∫ x, q (site j u v,firstPlane) x ∂P + ∫ x, q (site j u v,secondPlane) x ∂P ≤
        3 * (cone M u v - cone M (u+1) v)^2 + 3 * (cone M u v - cone M u (v+1))^2 +
          56 * Real.exp 1 * l * M := by
    rw [Finset.mem_Icc] at hu hv
    rw [mean3 _ ⟨rfl,site_zero _ _ _⟩,mean3 _ ⟨rfl,site_zero _ _ _⟩]
    have a1 : speed M ((site j u v,firstPlane).1 + unit (site j u v,firstPlane).2.val.2) =
        cone M (u+1) v := by
      change speed M (site j u v + unit 1) = _
      rw [site_first,speed_site]
    have a2 : speed M ((site j u v,secondPlane).1 + unit (site j u v,secondPlane).2.val.2) =
        cone M u (v+1) := by
      change speed M (site j u v + unit 2) = _
      rw [site_second,speed_site]
    have a0 (q : Plane) : speed M (site j u v,q).1 = cone M u v := speed_site _ _ _ _
    have b2 : ∫ x, (1 - R.trace (upper (combs M T j) (site j u v,secondPlane) x)) ∂P = 0 := by
      simp only [upper_second M T j hu.1 hv.1,R.identity,sub_self,integral_zero]
    have cn : (count M v : ℝ) ≤ 2 * M := by
      have : count M v ≤ 2 * M := by unfold count; omega
      exact_mod_cast this
    have b1 : ∫ x, (1 - R.trace (upper (combs M T j) (site j u v,firstPlane) x)) ∂P ≤
        Real.exp 1 * l * (2 * M) := by
      simp only [upper_first R M T j hu.1 hv.1]
      refine (thin_loss h hb _ ?_).trans (mul_le_mul_of_nonneg_left cn (by positivity))
      refine (mul_le_mul_of_nonneg_left cn (by positivity)).trans ?_
      linarith only [s2]
    have c1 := face_loss h hb s1 (site j u v,firstPlane)
    have c2 := face_loss h hb s1 (site j u v,secondPlane)
    rw [a1,a2,a0,b2]
    obtain ⟨p0,p1⟩ := sq1 u v
    obtain ⟨q0,q1⟩ := sq1 (u+1) v
    have el : 0 ≤ Real.exp 1 * l := by positivity
    have elM : Real.exp 1 * l ≤ Real.exp 1 * l * M := le_mul_of_one_le_right el M1
    have d1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 24 * cone M (u+1) v^2 by positivity)
    have d2 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 4 * cone M u v^2 by positivity)
    have d3 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ 4 * cone M u v^2 by positivity)
    have f1 := mul_le_mul_of_nonneg_right q1 (show 0 ≤ 48 * (Real.exp 1 * l * M) by positivity)
    have f2 := mul_le_mul_of_nonneg_right p1 (show 0 ≤ 8 * (Real.exp 1 * l) by positivity)
    linarith only [d1,d2,d3,f1,f2,elM]
  refine (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => each u v hu hv).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Int.card_Icc]
  have r1 := cone_first hM
  have r2 := cone_second hM
  have ct : (((M:ℤ) + 1 - -(M:ℤ)).toNat : ℝ) = 2 * M + 1 := by
    have : ((M:ℤ) + 1 - -(M:ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [ct]
  have area : (2 * (M:ℝ) + 1) * ((2 * M + 1) * (56 * Real.exp 1 * l * M)) ≤ 172 / level M := by
    have a : (2 * (M:ℝ) + 1)^2 ≤ 9 * (M:ℝ)^2 := by nlinarith only [M1]
    have b : (2 * (M:ℝ) + 1) * ((2 * M + 1) * (56 * Real.exp 1 * l * M)) ≤
        9 * (M:ℝ)^2 * (56 * Real.exp 1 * l * M) := by
      have := mul_le_mul_of_nonneg_right a (show 0 ≤ 56 * Real.exp 1 * l * M by positivity)
      linarith only [this]
    have c : 9 * (M:ℝ)^2 * (56 * Real.exp 1 * l * M) * M ≤ 172 := by
      have := mul_le_mul_of_nonneg_left small (show 0 ≤ 63 * Real.exp 1 by positivity)
      nlinarith only [this,e3]
    rw [le_div_iff₀ (by linarith only [lev])]
    have d := level_le M
    have nn : 0 ≤ 9 * (M:ℝ)^2 * (56 * Real.exp 1 * l * M) := by positivity
    calc _ ≤ 9 * (M:ℝ)^2 * (56 * Real.exp 1 * l * M) * level M :=
          mul_le_mul_of_nonneg_right b (by linarith only [lev])
      _ ≤ 9 * (M:ℝ)^2 * (56 * Real.exp 1 * l * M) * M := mul_le_mul_of_nonneg_left d nn
      _ ≤ 172 := c
  have tot : 196 / level M = 3 * (4 / level M) + 3 * (4 / level M) + 172 / level M := by ring
  rw [tot]
  linarith only [r1,r2,area]

end
end
end Theory.WilsonPlaneFrames
