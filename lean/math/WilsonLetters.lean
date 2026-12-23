import math.WilsonAxialForm

/-!
# Polynomials in the matrix entries of finitely many links

`letter e k` is a normalized real or imaginary part of a matrix entry of ρ at the link e. A
function v of the links E is dominated by the k-th power of `agree E` (`Dom`) if agree^k - v ⊗ v
is positive definite. Products of k letters have this property, whatever the number of links.

Every continuous function of the matrices ρ(z e), e in S, is a uniform limit of polynomials in
the letters (`Thru.mem`).
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius
noncomputable section

/-! ## The parts of a matrix -/

section
variable {N : Type}

/-- Real and imaginary parts of the entries of a matrix. -/
def part (k : N × N × Bool) (m : Matrix N N ℂ) : ℝ :=
  if k.2.2 then (m k.1 k.2.1).re else (m k.1 k.2.1).im

theorem part_cont (k : N × N × Bool) : Continuous (part k) := by
  have a : Continuous fun m : Matrix N N ℂ => m k.1 k.2.1 :=
    (continuous_apply k.2.1).comp (continuous_apply k.1)
  unfold part
  split_ifs
  · exact Complex.continuous_re.comp a
  exact Complex.continuous_im.comp a

theorem part_ext {m m' : Matrix N N ℂ} (h : ∀ k, part k m = part k m') : m = m' :=
  Matrix.ext fun i j => Complex.ext (h (i,j,true)) (h (i,j,false))

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)

theorem trace_parts (x y : G) : R.trace (x * y⁻¹) =
    (Fintype.card N : ℝ)⁻¹ * ∑ k : N × N × Bool, part k (R.ρ x) * part k (R.ρ y) := by
  rw [R.entries]
  simp [Fintype.sum_prod_type,part]

/-- The normalized part k of the matrix ρ g. -/
def tone (k : N × N × Bool) (g : G) : ℝ := (√(Fintype.card N))⁻¹ * part k (R.ρ g)

theorem tone_cont (k : N × N × Bool) : Continuous (tone R k) :=
  continuous_const.mul ((part_cont k).comp R.cont)

theorem trace_tones (x y : G) : R.trace (x * y⁻¹) = ∑ k, tone R k x * tone R k y := by
  rw [trace_parts,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have a : (√(Fintype.card N))⁻¹ * (√(Fintype.card N))⁻¹ = (Fintype.card N : ℝ)⁻¹ := by
    rw [← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [← a,tone,tone]
  ring

end

/-! ## Functions of finitely many links -/

section
variable [Extra] {G : Type} {A : Type*}

/-- The function f depends only on the links in S. -/
def Sees (S : Finset Cell) (f : (Cell → G) → A) : Prop :=
  ∀ x y, (∀ e ∈ S, x e = y e) → f x = f y

theorem Sees.mono {S T : Finset Cell} {f : (Cell → G) → A} (u : Sees S f) (h : S ⊆ T) :
    Sees T f := fun x y k => u x y fun e he => k e (h he)

/-- The link whose value is read by the reflected configuration. -/
def facing (e : Cell) : Cell :=
  (Function.update e.1 1 (if e.2 = 1 then -(e.1 1) - 1 else -(e.1 1)),e.2)

theorem facing_facing (e : Cell) : facing (facing e) = e := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 1
  · subst h
    simp only [facing,Function.update_self]
    split_ifs <;> ring
  simp only [facing,Function.update_of_ne h]

theorem facing_time (e : Cell) : (facing e).1 0 = e.1 0 := by
  have h : (0 : Axis) ≠ 1 := Ne.symm WilsonMidplane.apart
  simp [facing,h]

theorem facing_side (e : Cell) :
    (facing e).1 1 = if e.2 = 1 then -(e.1 1) - 1 else -(e.1 1) := by
  simp [facing]

theorem mirror_apply [Group G] (z : Cell → G) (e : Cell) :
    reflectAlong 1 z e = if e.2 = 1 then (z (facing e))⁻¹ else z (facing e) := by
  unfold reflectAlong facing
  split_ifs <;> rfl

/-- The link which is read after a shift. -/
def moved (a : Axis → ℤ) (e : Cell) : Cell := (e.1 + a,e.2)

theorem moved_inj (a : Axis → ℤ) : Function.Injective (moved a) := fun e i h =>
  Prod.ext (add_right_cancel (congrArg Prod.fst h))
    (congrArg Prod.snd h : (moved a e).2 = (moved a i).2)

theorem facing_inj : Function.Injective facing := fun e i h => by
  rw [← facing_facing e,h,facing_facing]

end

/-! ## Dominated functions -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

/-- The function v of the links E is dominated by the k-th power of `agree E`. -/
structure Dom (E : Finset Cell) (k : ℕ) (v : (Cell → G) → ℝ) : Prop where
  cont : Continuous v
  sees : Sees E v
  under : Squares fun a b => agree R E a b ^ k - v a * v b

variable {R} {E F : Finset Cell} {k l : ℕ} {v w : (Cell → G) → ℝ}

theorem Dom.one : Dom R E 0 fun _ => 1 := by
  refine ⟨continuous_const,fun _ _ _ => rfl,?_⟩
  simp only [pow_zero,mul_one,sub_self]
  exact Squares.constant le_rfl

theorem Dom.mul (d : Dom R E k v) (c : Dom R E l w) : Dom R E (k+l) fun z => v z * w z := by
  refine ⟨d.cont.mul c.cont,fun x y h => by rw [d.sees x y h,c.sees x y h],?_⟩
  have a := (((agree_squares R E).power k).mul c.under).add
    ((Squares.basic w c.cont).mul d.under)
  convert a using 3
  ring

omit [Extra] in
theorem power_sub {X : Type} [TopologicalSpace X] {A B : X → X → ℝ} (hA : Squares A)
    (hB : Squares B) (h : Squares fun a b => A a b - B a b) (k : ℕ) :
    Squares fun a b => A a b ^ k - B a b ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero,sub_self]
    exact Squares.constant le_rfl
  | succ k ih =>
    convert ((hA.power k).mul h).add (ih.mul hB) using 3
    ring

theorem agree_mono (h : E ⊆ F) : Squares fun a b => agree R F a b - agree R E a b := by
  classical
  have a (e : Cell) : Squares fun a b : Cell → G => 1 + R.trace (a e * (b e)⁻¹) :=
    (Squares.constant zero_le_one).add
      (R.squares (u := fun x : Cell → G => x e) (continuous_apply e))
  convert Squares.sum (F \ E) _ a using 3 with x y
  rw [agree,agree,← Finset.sum_sdiff h]
  ring

theorem Dom.mono (d : Dom R E k v) (h : E ⊆ F) : Dom R F k v := by
  refine ⟨d.cont,d.sees.mono h,?_⟩
  convert (power_sub (agree_squares R F) (agree_squares R E) (agree_mono h) k).add d.under using 3
  ring

theorem Dom.comp (d : Dom R E k v) {g : (Cell → G) → Cell → G} (hg : Continuous g)
    (a : ∀ x y, agree R E (g x) (g y) = agree R F x y)
    (s : ∀ x y, (∀ e ∈ F, x e = y e) → ∀ e ∈ E, g x e = g y e) : Dom R F k fun z => v (g z) := by
  refine ⟨d.cont.comp hg,fun x y h => d.sees _ _ (s x y h),?_⟩
  have b := squares_comp d.under hg
  simp only [a] at b
  exact b

variable [Nonempty N]

omit [Nonempty N] in
theorem Dom.tone {e : Cell} (he : e ∈ E) (k : N × N × Bool) :
    Dom R E 1 fun z => tone R k (z e) := by
  classical
  have ce : Continuous fun z : Cell → G => z e := continuous_apply e
  refine ⟨(tone_cont R k).comp ce,fun x y h => by rw [h e he],?_⟩
  have a (e : Cell) : Squares fun a b : Cell → G => 1 + R.trace (a e * (b e)⁻¹) :=
    (Squares.constant zero_le_one).add
      (R.squares (u := fun x : Cell → G => x e) (continuous_apply e))
  have b := (Squares.sum (E.erase e) _ a).add (Squares.sum (Finset.univ.erase k)
    (fun k a b => Theory.WilsonRail.tone R k (a e) * Theory.WilsonRail.tone R k (b e))
      fun k => Squares.basic (fun z : Cell → G => Theory.WilsonRail.tone R k (z e))
        ((tone_cont R k).comp ce))
  convert b.add (Squares.constant zero_le_two) using 3 with x y
  rw [pow_one,agree,← Finset.add_sum_erase E _ he,trace_tones R (x e),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  ring

omit [Nonempty N] in
theorem agree_mirror (E : Finset Cell) (x y : Cell → G) :
    agree R E (reflectAlong 1 x) (reflectAlong 1 y) = agree R (E.image facing) x y := by
  classical
  unfold agree
  rw [Finset.sum_image facing_inj.injOn]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun e _ => congrArg (1 + ·) ?_)
  rw [mirror_apply,mirror_apply]
  split_ifs
  · rw [inv_inv,← R.inverse,mul_inv_rev,inv_inv,← R.cyclic]
  rfl

omit [Nonempty N] in
theorem agree_shift (E : Finset Cell) (a : Axis → ℤ) (x y : Cell → G) :
    agree R E (shift a x) (shift a y) = agree R (E.image (moved a)) x y := by
  classical
  unfold agree
  rw [Finset.sum_image (moved_inj a).injOn]
  rfl

omit [Nonempty N] in
theorem Dom.mirror [IsTopologicalGroup G] (d : Dom R E k v) :
    Dom R (E.image facing) k fun z => v (reflectAlong 1 z) := by
  refine d.comp (along_cont 1) (agree_mirror E) fun x y h e he => ?_
  rw [mirror_apply,mirror_apply,h _ (Finset.mem_image_of_mem _ he)]

omit [Nonempty N] in
theorem Dom.shift (d : Dom R E k v) (a : Axis → ℤ) :
    Dom R (E.image (moved a)) k fun z => v (shift a z) :=
  d.comp (shift_cont a) (agree_shift E a) fun _ _ h _ he => h _ (Finset.mem_image_of_mem _ he)

end

/-! ## Density of the polynomials -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

/-- The value at the link e of the part k. -/
def letter (e : Cell) (k : N × N × Bool) : C(Cell → G,ℝ) :=
  ⟨fun z => tone R k (z e),(tone_cont R k).comp (continuous_apply e)⟩

/-- The letters at the links in S. -/
def letters (S : Finset Cell) : Set C(Cell → G,ℝ) := {f | ∃ e ∈ S, ∃ k, f = letter R e k}

/-- A continuous function which depends only on the matrices ρ(z e), e in S. -/
structure Thru {A : Type*} [TopologicalSpace A] (S : Finset Cell) (f : (Cell → G) → A) :
    Prop where
  cont : Continuous f
  fiber : ∀ x y : Cell → G, (∀ e ∈ S, R.ρ (x e) = R.ρ (y e)) → f x = f y

variable {R} {S T : Finset Cell} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

theorem Thru.sees {f : (Cell → G) → A} (h : Thru R S f) : Sees S f :=
  fun x y k => h.fiber x y fun e he => congrArg R.ρ (k e he)

theorem Thru.mono {f : (Cell → G) → A} (h : Thru R S f) (st : S ⊆ T) : Thru R T f :=
  ⟨h.cont,fun x y k => h.fiber x y fun e he => k e (st he)⟩

theorem Thru.map {f : (Cell → G) → A} (h : Thru R S f) {g : A → B} (hg : Continuous g) :
    Thru R S fun z => g (f z) :=
  ⟨hg.comp h.cont,fun x y k => congrArg g (h.fiber x y k)⟩

theorem Thru.pair {f : (Cell → G) → A} {g : (Cell → G) → B} (h : Thru R S f) (k : Thru R S g) :
    Thru R S fun z => (f z,g z) :=
  ⟨h.cont.prodMk k.cont,fun x y l => Prod.ext (h.fiber x y l) (k.fiber x y l)⟩

theorem Thru.link {e : Cell} (he : e ∈ S) : Thru R S fun z => R.ρ (z e) :=
  ⟨R.cont.comp (continuous_apply e),fun _ _ k => k e he⟩

theorem Thru.const (a : A) : Thru R S fun _ => a := ⟨continuous_const,fun _ _ _ => rfl⟩

variable [CompactSpace G] [Nonempty N]

/-- **The polynomials are dense.** -/
theorem Thru.mem {f : C(Cell → G,ℝ)} (h : Thru R S f) :
    f ∈ (Algebra.adjoin ℝ (letters R S)).topologicalClosure := by
  classical
  let Y := S → Matrix N N ℂ
  let q : C(Cell → G,Y) := ⟨fun z e => R.ρ (z e),
    continuous_pi fun e => R.cont.comp (continuous_apply _)⟩
  let K : Set Y := Set.range q
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_range q.continuous)
  let q' : C(Cell → G,K) := ⟨fun z => ⟨q z,z,rfl⟩,q.continuous.subtype_mk _⟩
  let d : ℝ := (√(Fintype.card N))⁻¹
  have hd : d ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  let u (p : S × N × N × Bool) : C(K,ℝ) := ⟨fun y => d * part p.2 (y.1 p.1),
    continuous_const.mul ((part_cont p.2).comp ((continuous_apply p.1).comp
      continuous_subtype_val))⟩
  let U := Algebra.adjoin ℝ (Set.range u)
  have sep : U.SeparatesPoints := by
    intro x y hxy
    have : ∃ e : S, x.1 e ≠ y.1 e := by
      by_contra! k
      exact hxy (Subtype.ext (funext k))
    obtain ⟨e,he⟩ := this
    have : ∃ k, part k (x.1 e) ≠ part k (y.1 e) := by
      by_contra! k
      exact he (part_ext k)
    obtain ⟨k,hk⟩ := this
    exact ⟨u (e,k),⟨u (e,k),Algebra.subset_adjoin ⟨_,rfl⟩,rfl⟩,fun h =>
      hk (mul_left_cancel₀ hd h)⟩
  have top := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints U sep
  have quo : IsQuotientMap q' := q'.continuous.isClosedMap.isQuotientMap q'.continuous
    fun ⟨_,z,hz⟩ => ⟨z,Subtype.ext hz⟩
  have fac : Function.FactorsThrough f q' := fun x y k =>
    h.fiber x y fun e he => congrFun (congrArg Subtype.val k) ⟨e,he⟩
  let g : C(K,ℝ) := quo.lift f fac
  have gm : g ∈ closure (U : Set C(K,ℝ)) := by
    have : g ∈ U.topologicalClosure := top ▸ Algebra.mem_top
    exact this
  have e : f = g.comp q' := (quo.lift_comp f fac).symm
  let back : C(K,ℝ) →ₐ[ℝ] C(Cell → G,ℝ) := ContinuousMap.compRightAlgHom ℝ ℝ q'
  change f ∈ closure (Algebra.adjoin ℝ (letters R S) : Set C(Cell → G,ℝ))
  rw [e]
  refine map_mem_closure (f := fun g : C(K,ℝ) => g.comp q') (ContinuousMap.continuous_precomp q')
    gm fun p hp => ?_
  have m : U ≤ (Algebra.adjoin ℝ (letters R S)).comap back := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨p,rfl⟩
    exact Algebra.subset_adjoin ⟨p.1.1,p.1.2,p.2,rfl⟩
  exact m hp

end

end
end Theory.WilsonRail
