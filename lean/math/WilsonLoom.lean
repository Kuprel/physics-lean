import math.WilsonBlocks
import math.WilsonParts
import math.WilsonMiddle
import math.WilsonPathStep

/-!
# Families of routes

A loom of length r gives routes from the sites h of a cross section at x₁ = 0 to the sites k + r of
the cross section at x₁ = r, for every pair (h,k) and every ω in a finite set. The reflection of the
slab 0 ≤ x₁ ≤ r maps the family to itself. The matrix of a loom has the parts

  U(h,k) = (n |Ω|)⁻¹ ∑_ω ρ(way h k ω),  n = |Λ|,

as a function of the matrices of the links (`Loom.block`). It is affine in every link, and the
reflection turns it into the adjoint (`Loom.turned`).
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

/-! ## Closure properties -/

section
variable {ι J : Type} [Fintype ι] {V E F : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem mild_map (T : E →L[ℝ] F) {f : (ι → V) → E} (h : Mild f) : Mild fun x => T (f x) := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨T.continuous.comp c,‖T‖*C,a,by positivity,ha,fun x => (T.le_opNorm _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (k x) (norm_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem mild_add {f g : (ι → V) → E} (h : Mild f) (h' : Mild g) : Mild fun x => f x + g x := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  obtain ⟨c',C',a',hC',ha',k'⟩ := h'
  refine ⟨c.add c',C+C',a+a',by positivity,by positivity,fun x => (norm_add_le _ _).trans ?_⟩
  have s : 0 ≤ ∑ i, ‖x i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [add_mul C]
  refine add_le_add ((k x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC))
    ((k' x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC'))
  · nlinarith only [s,ha']
  nlinarith only [s,ha]

omit [InnerProductSpace ℝ E] in
theorem mild_sum (s : Finset J) {f : J → (ι → V) → E} (h : ∀ j, Mild (f j)) :
    Mild fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Mild.const (0 : E)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact mild_add (h j) ih

variable [InnerProductSpace ℝ V] [DecidableEq ι]

omit [Fintype ι] in
theorem lines_map (T : E →ₗ[ℝ] F) {f : (ι → V) → E} (h : Lines f) : Lines fun x => T (f x) := by
  intro i x
  obtain ⟨c,L,k⟩ := h i x
  exact ⟨T c,T ∘ₗ L,fun z => (congrArg T (k z)).trans (map_add T _ _)⟩

omit [Fintype ι] in
theorem lines_sum (s : Finset J) {f : J → (ι → V) → E} (h : ∀ j, Lines (f j)) :
    Lines fun x => ∑ j ∈ s, f j x := by
  intro i x
  choose c L k using fun j => h j i x
  refine ⟨∑ j ∈ s, c j,∑ j ∈ s, L j,fun z => ?_⟩
  simp only [k,Finset.sum_add_distrib,LinearMap.sum_apply]

end

/-! ## Looms -/

/-- A family of routes in the slice 0 from the sites h to the sites k shifted by r. -/
structure Loom [Extra] (G Λ Ω : Type) [Group G] (r : ℕ) where
  site : Λ → Axis → ℤ
  way : Λ → Λ → Ω → List Step
  turn : Ω ≃ Ω
  time : ∀ h, site h 0 = 0
  side : ∀ h, site h 1 = 0
  route : ∀ h k ω, Route (site h) (way h k ω) (site k + ahead r)
  nodup : ∀ h k ω, ((way h k ω).map Prod.fst).Nodup
  flat : ∀ h k ω, ∀ a ∈ way h k ω, a.1.1 0 = 0 ∧ a.1.2 ≠ 0 ∧ 0 ≤ a.1.1 1 ∧ a.1.1 1 < r
  mirror : ∀ h k ω (z : Cell → G),
    hol (way h k ω) (reflectAlong 1 (shift (ahead r) z)) = (hol (way k h (turn ω)) z)⁻¹

section
variable [Extra] {G Λ Ω : Type} [Group G] [Fintype Λ] [Fintype Ω] {r : ℕ} (T : Loom G Λ Ω r)

/-- The links of all routes. -/
def Loom.links : Finset Cell :=
  Finset.univ.biUnion fun q : Λ × Λ × Ω => ((T.way q.1 q.2.1 q.2.2).map Prod.fst).toFinset

theorem Loom.mem_links (h k : Λ) (ω : Ω) : ∀ a ∈ T.way h k ω, a.1 ∈ T.links := fun _ ha =>
  Finset.mem_biUnion.mpr ⟨(h,k,ω),Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map_of_mem ha)⟩

theorem Loom.flat_links : ∀ e ∈ T.links, e.1 0 = 0 ∧ e.2 ≠ 0 ∧ 0 ≤ e.1 1 ∧ e.1 1 < r :=
    fun e he => by
  obtain ⟨q,_,h⟩ := Finset.mem_biUnion.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact T.flat _ _ _ a ha

/-- The routes as words in the links of the loom. -/
def Loom.letters (h k : Λ) (ω : Ω) : List (T.links × Bool) :=
  inside (T.way h k ω) (T.mem_links h k ω)

theorem Loom.letters_nodup (h k : Λ) (ω : Ω) : ((T.letters h k ω).map Prod.fst).Nodup :=
  inside_nodup _ (T.nodup h k ω)

/-- The links in the slice 1. -/
def Loom.spot (e : T.links) : Cell := (e.1.1 + unit 0,e.1.2)

theorem Loom.spot_injective : Function.Injective T.spot := fun e f h => by
  obtain ⟨s,t⟩ := Prod.mk.inj h
  exact Subtype.ext (Prod.ext (add_right_cancel s) t)

theorem unit_side : (unit 0 : Axis → ℤ) 1 = 0 := by simp [unit]

theorem Loom.spot_flat (e : T.links) : (T.spot e).1 0 = 1 ∧ (T.spot e).2 ≠ 0 ∧
    0 ≤ (T.spot e).1 1 ∧ (T.spot e).1 1 < r := by
  obtain ⟨a,b,c,d⟩ := T.flat_links e.1 e.2
  have s : (T.spot e).1 1 = e.1.1 1 := by
    change e.1.1 1 + (unit 0 : Axis → ℤ) 1 = _
    rw [unit_side,add_zero]
  refine ⟨?_,b,s.symm ▸ c,s.symm ▸ d⟩
  change e.1.1 0 + (unit 0 : Axis → ℤ) 0 = 1
  simp [a,unit]

/-- The links of the loom in the slices 0 and 1. -/
def Loom.deck : Finset Cell :=
  Finset.univ.image T.spot ∪ Finset.univ.image fun e => opp (T.spot e)

theorem Loom.deck_flat : ∀ e ∈ T.deck, e.2 ≠ 0 ∧ (e.1 0 = 0 ∨ e.1 0 = 1) ∧
    0 ≤ e.1 1 ∧ e.1 1 < r := fun e he => by
  rcases Finset.mem_union.mp he with q | q
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp q
    obtain ⟨a,b,c⟩ := T.spot_flat i
    exact ⟨b,Or.inr a,c⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp q
  obtain ⟨a,b,c⟩ := T.spot_flat i
  have s : (opp (T.spot i)).1 1 = (T.spot i).1 1 := by simp [opp]
  refine ⟨b,Or.inl ?_,s.symm ▸ c⟩
  rw [opp_time,a,sub_self]

theorem Loom.deck_slab : Slab r T.deck := fun e he => by
  obtain ⟨_,_,c,d⟩ := T.deck_flat e he
  refine ⟨c,?_⟩
  change 0 ≤ (facing e).1 1 + ahead r 1
  have s : (facing e).1 1 = if e.2 = 1 then -(e.1 1) - 1 else -(e.1 1) := by
    simp only [facing,Function.update_self]
  rw [ahead_side,s]
  split_ifs <;> omega

variable (Λ Ω) in
/-- The weight of one route. -/
def share : ℝ := ((Fintype.card Λ : ℝ) * Fintype.card Ω)⁻¹

omit [Extra] in
theorem share_nonneg : 0 ≤ share Λ Ω := by unfold share; positivity

variable {N : Type} [Fintype N] [DecidableEq N] [DecidableEq Λ]

omit [Extra] [Fintype Λ] [Fintype N] [DecidableEq N] in
theorem patch_add (h k : Λ) (A B : Matrix N N ℂ) :
    patch h k (A + B) = patch h k A + patch h k B := by
  ext a b
  change (if a.1 = h ∧ b.1 = k then A a.2 b.2 + B a.2 b.2 else 0) =
    (if a.1 = h ∧ b.1 = k then A a.2 b.2 else 0) + if a.1 = h ∧ b.1 = k then B a.2 b.2 else 0
  split_ifs <;> simp

omit [Extra] [Fintype Λ] [Fintype N] [DecidableEq N] in
theorem patch_smul (h k : Λ) (c : ℝ) (A : Matrix N N ℂ) :
    patch h k (c • A) = c • patch h k A := by
  ext a b
  change (if a.1 = h ∧ b.1 = k then c • A a.2 b.2 else 0) =
    c • if a.1 = h ∧ b.1 = k then A a.2 b.2 else 0
  split_ifs <;> simp

/-- A matrix as one part, as a linear map. -/
def lay (h k : Λ) : Matrix N N ℂ →ₗ[ℝ] Frob (Λ × N) where
  toFun A := ofMat (patch h k A)
  map_add' A B := congrArg ofMat (patch_add h k A B)
  map_smul' c A := congrArg ofMat (patch_smul h k c A)

/-- The matrix of a loom. -/
def Loom.block (m : T.links → Matrix N N ℂ) : Matrix (Λ × N) (Λ × N) ℂ :=
  ∑ h, ∑ k, ∑ ω, share Λ Ω • patch h k (word (T.letters h k ω) m)

theorem Loom.block_lay (m : T.links → Matrix N N ℂ) : ofMat (T.block m) =
    ∑ h, ∑ k, ∑ ω, share Λ Ω • lay h k (word (T.letters h k ω) m) := by
  simp only [block,map_sum,map_smul]
  rfl

theorem Loom.cut_block (h k : Λ) (m : T.links → Matrix N N ℂ) :
    cut h k (T.block m) = ∑ ω, share Λ Ω • word (T.letters h k ω) m := by
  simp only [block,cut_sum,cut_smul,cut_patch]
  rw [Finset.sum_eq_single h (fun h' _ n => ?_) (by simp),
    Finset.sum_eq_single k (fun k' _ n => ?_) (by simp)]
  · simp
  · simp [n.symm]
  simp [n.symm]

theorem Loom.block_mild : Mild fun m : T.links → Matrix N N ℂ => ofMat (T.block m) := by
  simp only [T.block_lay]
  refine mild_sum _ fun h => mild_sum _ fun k => mild_sum _ fun ω => ?_
  have w : Mild fun m : T.links → Matrix N N ℂ => word (T.letters h k ω) m := by
    simpa only [zero_add] using word_mild (T.letters h k ω) (0 : T.links → Matrix N N ℂ)
  exact mild_map (LinearMap.toContinuousLinearMap (share Λ Ω • lay (N := N) h k)) w

theorem Loom.block_lines : Lines fun m : T.links → Matrix N N ℂ => ofMat (T.block m) := by
  simp only [T.block_lay]
  refine lines_sum _ fun h => lines_sum _ fun k => lines_sum _ fun ω => ?_
  exact lines_map (share Λ Ω • lay (N := N) h k) fun i m => word_affine (T.letters_nodup h k ω) i m

variable [TopologicalSpace G] (R : Colour G N)

omit [DecidableEq Λ] in
theorem Loom.word_letters (h k : Λ) (ω : Ω) (z : Cell → G) :
    word (T.letters h k ω) (look R T.spot z) = R.ρ (hol (T.way h k ω) (shift (unit 0) z)) := by
  rw [hol_word]
  refine Eq.trans (word_inside (T.letters h k ω) fun c => R.ρ (shift (unit 0) z c)) ?_
  rw [letters,inside_val]

theorem Loom.cut_look (h k : Λ) (z : Cell → G) : cut h k (T.block (look R T.spot z)) =
    ∑ ω, share Λ Ω • R.ρ (hol (T.way h k ω) (shift (unit 0) z)) := by
  simp only [T.cut_block,T.word_letters]

omit [TopologicalSpace G] in
theorem lift_mirror (a : ℕ) (z : Cell → G) :
    shift (unit 0) (reflectAlong 1 (shift (ahead a) z)) =
      reflectAlong 1 (shift (ahead a) (shift (unit 0) z)) := by
  have n : (0 : Axis) ≠ 1 := Ne.symm WilsonMidplane.apart
  funext e
  have s : (moved (ahead a) (facing (moved (unit 0) e))) =
      moved (unit 0) (moved (ahead a) (facing e)) := by
    refine Prod.ext (funext fun b => ?_) rfl
    by_cases k : b = 1
    · subst k
      simp [moved,facing,unit_side]
    simp only [moved,facing,Pi.add_apply,Function.update_of_ne k]
    ring
  change reflectAlong 1 (shift (ahead a) z) (moved (unit 0) e) = _
  rw [mirror_apply,mirror_apply]
  change (if e.2 = 1 then (z (moved (ahead a) (facing (moved (unit 0) e))))⁻¹ else
    z (moved (ahead a) (facing (moved (unit 0) e)))) = _
  rw [s]
  rfl

/-- **The reflection of the slab turns the matrix into its adjoint.** -/
theorem Loom.turned (z : Cell → G) :
    T.block (look R T.spot (reflectAlong 1 (shift (ahead r) z))) =
      (T.block (look R T.spot z))ᴴ := by
  refine cut_ext fun h k => ?_
  rw [cut_star,T.cut_look,T.cut_look,Matrix.conjTranspose_sum]
  simp only [lift_mirror,T.mirror,R.unitary,Matrix.conjTranspose_smul,star_trivial]
  exact Equiv.sum_comp T.turn fun ω =>
    share Λ Ω • (R.ρ (hol (T.way k h ω) (shift (unit 0) z)))ᴴ

end

end
end Theory.WilsonLoom
