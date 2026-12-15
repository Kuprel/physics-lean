import FromAxioms.SphereCases

/-!
# The weight geometry of a transitive action on an even sphere

Use the nonzero weights W and roots R in the real dual of a maximal
commuting subalgebra. The hypotheses are listed explicitly in Data.
No classification of root systems is needed for the argument.
-/

namespace FromAxioms.SphereWeights
open scoped RealInnerProductSpace
open Set
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Basic (W R : Set E) : Prop where
  root : W ⊆ R
  nz : ∀ {a}, a ∈ R → a ≠ 0
  neg : ∀ {a}, a ∈ W → -a ∈ W
  reduced : ∀ {a}, a ∈ W → a + a ∉ R
  integral : ∀ {a b}, a ∈ R → b ∈ W → ∃ k : ℤ, 2 * ⟪a,b⟫ = k * ⟪a,a⟫
  reflect : ∀ {a b} {k : ℝ}, a ∈ W → b ∈ W → 2 * ⟪a,b⟫ = k * ⟪a,a⟫ →
    b - k • a ∈ W
  across : ∀ {a b}, a ∈ W → b ∈ W → ⟪a,b⟫ = 0 → a + b ∈ R

structure Data (W R : Set E) : Prop extends Basic W R where
  acute : ∀ {a b}, a ∈ W → b ∈ W → ⟪a,a⟫ = ⟪b,b⟫ → 2 * ⟪a,b⟫ = ⟪a,a⟫ →
    a + b ∈ R

variable {W R : Set E} (D : Data W R) {a b c : E}
include D

theorem pos (ha : a ∈ W) : 0 < ⟪a,a⟫ :=
  real_inner_self_pos.mpr (D.nz (D.root ha))

theorem orthogonal_lengths (ha : a ∈ W) (hb : b ∈ W) (h : ⟪a,b⟫ = 0) :
    ⟪a,a⟫ = ⟪b,b⟫ := by
  obtain ⟨k,hk⟩ := D.integral (D.across ha hb h) ha
  rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm a b, h] at hk
  have hp := pos D ha
  have hq := pos D hb
  have h1 : (0 : ℝ) < k := by
    by_contra! he
    nlinarith [mul_nonpos_of_nonpos_of_nonneg he (show 0 ≤ ⟪a,a⟫ + ⟪b,b⟫ by linarith)]
  have h2 : (k : ℝ) < 2 := by
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ ⟪a,a⟫ + ⟪b,b⟫ by linarith)]
  norm_cast at h1 h2
  have he : k = 1 := by omega
  rw [he, Int.cast_one] at hk
  linarith

theorem acute_angle (ha : a ∈ W) (hb : b ∈ W)
    (h : 0 < ⟪a,b⟫) (hle : ⟪b,b⟫ ≤ ⟪a,a⟫) (hne : a ≠ b) :
    2 * ⟪a,b⟫ = ⟪a,a⟫ := by
  obtain ⟨k,hk⟩ := D.integral (D.root ha) hb
  have hp := pos D ha
  have hn := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b] at hn
  have h1 : (0 : ℝ) < k := by nlinarith
  have h2 : (k : ℝ) < 2 := by nlinarith
  norm_cast at h1 h2
  have he : k = 1 := by omega
  simpa [he] using hk

theorem no_longer (ha : a ∈ W) (hb : b ∈ W) (h : 0 < ⟪a,b⟫)
    (hl : ⟪b,b⟫ < ⟪a,a⟫) : False := by
  have hp := pos D hb
  have hh := acute_angle D ha hb h hl.le (by rintro rfl; exact (lt_irrefl _ hl))
  obtain ⟨k,hk⟩ := D.integral (D.root hb) ha
  rw [real_inner_comm a b] at hk
  have h1 : (1 : ℝ) < k := by nlinarith
  have h4 : (k : ℝ) ≤ 4 := by
    have ht := real_inner_self_nonneg (x := a - (2 : ℝ) • b)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm a b] at ht
    nlinarith
  norm_cast at h1 h4
  have hc : a - (2 : ℝ) • b ∈ W := by
    rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
    · apply D.reflect hb ha
      rw [real_inner_comm a b]
      norm_num only [Int.cast_ofNat] at hk
      exact hk
    · have hg : a - b ∈ W := by
        have ht := D.neg (D.reflect ha hb (k := 1) (by linarith))
        simpa using ht
      have ht := D.reflect hb hg (k := 1) (by
        rw [inner_sub_right, real_inner_comm a b]
        norm_num only [Int.cast_ofNat] at hk
        linarith)
      rwa [one_smul, sub_sub, ← two_smul ℝ] at ht
    · norm_num only [Int.cast_ofNat] at hk
      have ht : a - (2 : ℝ) • b = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm a b]
        linarith
      exact (D.reduced hb (by rw [← two_smul ℝ, ← sub_eq_zero.mp ht]; exact D.root ha)).elim
  have he : ⟪a, a - (2 : ℝ) • b⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    linarith
  have hf := D.across ha (D.neg hc) (by rw [inner_neg_right, he, neg_zero])
  rw [← sub_eq_add_neg, sub_sub_cancel, two_smul] at hf
  exact D.reduced hb hf

theorem same_length (ha : a ∈ W) (hb : b ∈ W) : ⟪a,a⟫ = ⟪b,b⟫ := by
  wlog hl : ⟪b,b⟫ ≤ ⟪a,a⟫ generalizing a b
  · exact (this hb ha (le_of_not_ge hl)).symm
  rcases hl.eq_or_lt with he | he
  · exact he.symm
  rcases lt_trichotomy ⟪a,b⟫ 0 with h | h | h
  · exact (no_longer D ha (D.neg hb) (by rw [inner_neg_right]; linarith)
      (by rwa [inner_neg_left, inner_neg_right, neg_neg])).elim
  · exact orthogonal_lengths D ha hb h
  · exact (no_longer D ha hb h he).elim

theorem angles (ha : a ∈ W) (hb : b ∈ W) (hn : b ≠ a) (hm : b ≠ -a) :
    2 * ⟪a,b⟫ = ⟪a,a⟫ ∨ 2 * ⟪a,b⟫ = -⟪a,a⟫ ∨ ⟪a,b⟫ = 0 := by
  have he := same_length D ha hb
  rcases lt_trichotomy ⟪a,b⟫ 0 with h | h | h
  · have hv := acute_angle D ha (D.neg hb) (by rw [inner_neg_right]; linarith)
      (by rw [inner_neg_left, inner_neg_right, neg_neg, he]) (by
        intro h'
        exact hm (by rw [h', neg_neg]))
    rw [inner_neg_right] at hv
    exact .inr (.inl (by linarith))
  · exact .inr (.inr h)
  · exact .inl (acute_angle D ha hb h he.ge hn.symm)

omit D in
theorem small_integer {x y : ℝ} (h : |x| < y) (k : ℤ) (he : x = k * y) : x = 0 := by
  by_cases hk : k = 0
  · simp [he,hk]
  have hp : 0 < y := lt_of_le_of_lt (abs_nonneg _) h
  have ht : 1 ≤ |(k : ℝ)| := by
    norm_cast
    exact Int.one_le_abs hk
  rw [he, abs_mul, abs_of_pos hp] at h
  nlinarith

theorem other (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (h : 2 * ⟪a,b⟫ = ⟪a,a⟫)
    (hn : c ≠ a) (hm : c ≠ -a) (hs : c ≠ b) (ht : c ≠ -b) :
    c = a - b ∨ c = b - a := by
  have hp := pos D ha
  have he := same_length D ha hb
  have hf := same_length D ha hc
  have hu := angles D ha hc hn hm
  have hv := angles D hb hc hs ht
  obtain ⟨k,hk⟩ := D.integral (D.acute ha hb he h) hc
  have hz : 2 * ⟪a + b,c⟫ = 0 := by
    apply small_integer _ k hk
    simp only [inner_add_left, inner_add_right, real_inner_comm a b]
    rw [abs_lt]
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
      constructor <;> linarith
  rw [inner_add_left] at hz
  rcases hu with hu | hu | hu
  · left
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, real_inner_comm a b,
      real_inner_comm a c, real_inner_comm b c]
    linarith
  · right
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, real_inner_comm a b,
      real_inner_comm a c, real_inner_comm b c]
    linarith
  · obtain ⟨l,hl⟩ := D.integral (D.across ha hc hu) hb
    have hz' : 2 * ⟪a+c,b⟫ = 0 := by
      apply small_integer _ l hl
      simp only [inner_add_left, inner_add_right, real_inner_comm a c, real_inner_comm b c]
      rw [abs_lt]
      constructor <;> linarith
    rw [inner_add_left, real_inner_comm b c] at hz'
    linarith

def Hexagon (W : Set E) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, 2 * ⟪a,b⟫ = ⟪a,a⟫ ∧ W = {a,-a,b,-b,a-b,b-a}

def Axes (W : Set E) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, b ≠ a → b ≠ -a → ⟪a,b⟫ = 0

theorem hexagon (ha : a ∈ W) (hb : b ∈ W) (h : 2 * ⟪a,b⟫ = ⟪a,a⟫) :
    Hexagon W := by
  refine ⟨a,ha,b,hb,h,Subset.antisymm ?_ ?_⟩
  · intro c hc
    simp only [mem_insert_iff, mem_singleton_iff]
    by_cases hn : c = a
    · exact .inl hn
    by_cases hm : c = -a
    · exact .inr (.inl hm)
    by_cases hs : c = b
    · exact .inr (.inr (.inl hs))
    by_cases ht : c = -b
    · exact .inr (.inr (.inr (.inl ht)))
    exact .inr (.inr (.inr (.inr (other D ha hb hc h hn hm hs ht))))
  · have ht := D.reflect ha hb (k := 1) (by linarith)
    rw [one_smul] at ht
    have hs := D.neg ht
    rw [neg_sub] at hs
    intro c hc
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> solve_by_elim [D.neg]

theorem dichotomy : Axes W ∨ Hexagon W := by
  by_cases h : Axes W
  · exact .inl h
  right
  unfold Axes at h
  push Not at h
  obtain ⟨a,ha,b,hb,hn,hm,h⟩ := h
  rcases angles D ha hb hn hm with h' | h' | h'
  · exact hexagon D ha hb h'
  · exact hexagon D ha (D.neg hb) (by rw [inner_neg_right]; linarith)
  · exact (h h').elim

theorem hexagon_size (hh : Hexagon W) : W.ncard = 6 := by
  obtain ⟨a,ha,b,hb,h,he⟩ := hh
  have hp := pos D ha
  have hf := same_length D ha hb
  let f (x : E) := ⟪a,x⟫ + 4 * ⟪b,x⟫
  rw [he]
  have hd : ∀ x y, f x ≠ f y → x ≠ y := fun _ _ => mt (congrArg f)
  rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_insert_of_notMem,
    ncard_insert_of_notMem, ncard_pair]
  all_goals
    try simp only [mem_insert_iff, mem_singleton_iff, not_or]
    repeat' apply And.intro
    all_goals
      apply hd
      simp only [f, inner_neg_right, inner_sub_right, real_inner_comm a b]
      linarith

/-- A single torus parameter gives a half-turn on every weight plane. -/
theorem simultaneous (hw : W.Finite) (hx : Axes W) :
    ∃ t : E, ∀ a ∈ W, ⟪a,t⟫ = 1 ∨ ⟪a,t⟫ = -1 := by
  suffices ∀ S : Set E, S.Finite → S ⊆ W →
      ∃ t : E, ∀ a ∈ S, ⟪a,t⟫ = 1 ∨ ⟪a,t⟫ = -1 from this W hw Subset.rfl
  intro S hs
  induction S, hs using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0,by simp⟩
  | @insert a S _ _ ih =>
    intro hw'
    have ha := hw' (mem_insert a S)
    have hs : S ⊆ W := (subset_insert a S).trans hw'
    obtain ⟨t,ht⟩ := ih hs
    by_cases h : -a ∈ S
    · refine ⟨t,forall_mem_insert.mpr ⟨?_,ht⟩⟩
      have he := ht _ h
      rw [inner_neg_left] at he
      rcases he with he | he
      · right; linarith
      · left; linarith
    rename_i hn
    refine ⟨t + ((1 - ⟪a,t⟫) / ⟪a,a⟫) • a, forall_mem_insert.mpr ⟨.inl ?_,?_⟩⟩
    · rw [inner_add_right, real_inner_smul_right, div_mul_cancel₀ _ (pos D ha).ne']
      ring
    · intro b hb
      have he := hx a ha b (hs hb) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction)
      rw [inner_add_right, real_inner_smul_right, real_inner_comm a b, he, mul_zero, add_zero]
      exact ht b hb

omit D
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem half_norm {A B : Module.End ℂ V} {v : V}
    (had : ∀ x y, inner ℂ (A x) y = inner ℂ x (B y)) (hv : ‖v‖ = 1)
    (h : B (A v) = (1 / 2 : ℂ) • v) : ‖A v‖ ^ 2 = 1 / 2 := by
  have he := had v (A v)
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at he
  apply Complex.ofReal_injective
  push_cast
  simpa using he

/-- A pair of raising operators at angle 60 degrees cannot commute.
Here B w is the negative of the zero-weight unit vector. -/
theorem noncommuting {A B A' B' : Module.End ℂ V} {v w : V}
    (ha : ∀ x y, inner ℂ (A x) y = inner ℂ x (A' y))
    (hb : ∀ x y, inner ℂ (B x) y = inner ℂ x (B' y))
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hx : A' (A w) = (1 / 2 : ℂ) • w) (hy : B (B' v) = (1 / 2 : ℂ) • v)
    (hz : A (B w) = -v) : A * B ≠ B * A := by
  intro he
  have h1 := half_norm ha hw hx
  have h2 := half_norm (A := B') (B := B) (fun x y => by
    rw [← inner_conj_symm, ← hb, inner_conj_symm]) hv hy
  have h3 : B (A w) = -v := by rw [← Module.End.mul_apply, ← he]; exact hz
  have ht := norm_inner_le_norm (𝕜 := ℂ) (A w) (B' v)
  rw [← hb, h3, inner_neg_left, inner_self_eq_norm_sq_to_K, hv] at ht
  simp at ht
  nlinarith [sq_nonneg (‖A w‖ - ‖B' v‖)]

end

open Matrix ThreeDimensions Turns G2Form
variable {n : ℕ}
local notation "M" => Matrix (Coord n) (Coord n) ℝ

structure Raising (n : ℕ) (W R : Set E) where
  X : E → Module.End ℂ (EuclideanSpace ℂ (Coord n))
  adj : E → Module.End ℂ (EuclideanSpace ℂ (Coord n))
  unit : E → EuclideanSpace ℂ (Coord n)
  norm : ∀ a ∈ W, ‖unit a‖ = 1
  dual : ∀ a ∈ W, ∀ x y, inner ℂ (X a x) y = inner ℂ x (adj a y)
  pole : ∀ a ∈ W, ∀ b ∈ W, X a (X b (unit (-b))) = -unit a
  shift : ∀ a ∈ W, ∀ b ∈ W, a + b ≠ 0 → a + b ∉ R → X a * X b = X b * X a
  absent : ∀ a ∈ W, ∀ b ∈ W, a + b ≠ 0 → a + b ∉ W →
    X a (unit b) = 0 ∧ adj a (unit (-b)) = 0
  diagonal : ∀ a ∈ W, ∀ b ∈ W, X a (adj a (unit b)) - adj a (X a (unit b)) =
    ((⟪a,b⟫ / ⟪a,a⟫ : ℝ) : ℂ) • unit b

theorem sum_root (B : Basic W R) (L : Raising n W R) (ha : a ∈ W) (hb : b ∈ W) (hm : -b ∈ W)
    (hne : a + b ≠ 0)
    (he : ⟪a,a⟫ = ⟪b,b⟫) (h : 2 * ⟪a,b⟫ = ⟪a,a⟫) : a + b ∈ R := by
  by_contra hn
  have ht : 2 * ⟪b,a⟫ = ⟪b,b⟫ := by rw [real_inner_comm a b,h,he]
  have h0 := real_inner_self_pos.mpr (B.nz (B.root ha))
  have hv : a + b ∉ W := fun h => hn (B.root h)
  have h1 := (L.absent a ha b hb hne hv).2
  have h2 := (L.absent b hb a ha (by rwa [add_comm]) (by rwa [add_comm])).1
  have hx := L.diagonal a ha _ hm
  have hy := L.diagonal b hb a ha
  have he1 : ⟪a,-b⟫ / ⟪a,a⟫ = -(1 / 2) := by
    rw [inner_neg_right, div_eq_iff h0.ne']
    linarith
  have he2 : ⟪b,a⟫ / ⟪b,b⟫ = 1 / 2 := by
    rw [div_eq_iff (he ▸ h0.ne')]
    linarith
  rw [h1, map_zero, zero_sub, he1, Complex.ofReal_neg, neg_smul, neg_inj] at hx
  rw [h2, map_zero, sub_zero, he2] at hy
  push_cast at hx hy
  exact noncommuting (L.dual a ha) (L.dual b hb) (L.norm a ha) (L.norm _ hm)
    hx hy (L.pole a ha b hb) (L.shift a ha b hb hne hn)

theorem dataOfRaising (B : Basic W R) (L : Raising n W R) : Data W R where
  toBasic := B
  acute := by
    intro a b ha hb he h
    apply sum_root B L ha hb (B.neg hb) _ he h
    intro h0
    have ht : ⟪a,a + b⟫ = 0 := by rw [h0, inner_zero_right]
    rw [inner_add_right] at ht
    have hp := real_inner_self_pos.mpr (B.nz (B.root ha))
    linarith

/-- The real directions of the weight planes together with a fixed pole span the
space. Parameters are measured in half-turns. -/
structure Planes (G : Set M) (W : Set E) where
  axis : Coord n → ℝ
  unit : axis ⬝ᵥ axis = 1
  dir : E → Coord n → ℝ
  perp : ∀ a ∈ W, axis ⬝ᵥ dir a = 0
  span : Submodule.span ℝ (insert axis (dir '' W)) = ⊤
  act : ∀ t : E, ∃ g ∈ G, g *ᵥ axis = axis ∧ ∀ a ∈ W,
    ⟪a,t⟫ = 1 ∨ ⟪a,t⟫ = -1 → g *ᵥ dir a = -dir a

open SphereGroups

theorem axes_full {G : Set M} (hg : TransitiveRotations G) (hn : Even n)
    (B : Data W R) (P : Planes G W) (hf : W.Finite) (h : Axes W) :
    G = Matrix.specialOrthogonalGroup (Coord n) ℝ := by
  obtain ⟨t,ht⟩ := simultaneous B hf h
  obtain ⟨g,hg',hp,hd⟩ := P.act t
  have he : g.mulVecLin = (axial P.axis).mulVecLin := by
    apply LinearMap.ext_on P.span
    intro v hv
    change g *ᵥ v = axial P.axis *ᵥ v
    rw [axial, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    rcases hv with rfl | ⟨a,ha,rfl⟩
    · rw [hp,P.unit,MulOpposite.op_one,one_smul,two_smul,add_sub_cancel_right]
    · rw [hd a ha (ht a ha),P.perp a ha,MulOpposite.op_zero,zero_smul,smul_zero,zero_sub]
  have eq : g = axial P.axis := Matrix.mulVec_injective (congrArg DFunLike.coe he)
  exact full_of_axial hn hg P.unit (eq ▸ hg')

structure Spectrum (G : Set M) (W R : Set E) where
  roots : Basic W R
  size : W.ncard = n
  finite : W.Finite
  planes : Planes G W
  raising : Raising n W R

theorem full_or_six {G : Set M} (hg : TransitiveRotations G) (hn : Even n)
    (S : Spectrum G W R) :
    G = Matrix.specialOrthogonalGroup (Coord n) ℝ ∨ (n = 6 ∧ Hexagon W) := by
  have h := dataOfRaising S.roots S.raising
  rcases dichotomy h with hx | hx
  · exact .inl (axes_full hg hn h S.planes S.finite hx)
  · exact .inr ⟨S.size.symm.trans (hexagon_size h hx), hx⟩

end
end FromAxioms.SphereWeights
