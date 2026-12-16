import FromAxioms.LovelockAffinity

/-!
# Elementary changes of Lorentz frame

A spatial cycle, a boost and reflections will suffice. The reflection
identity also lets us split a quadratic reading into contributions along
an axis and in the complementary coordinate hyperplane.
-/

namespace FromAxioms.Lovelock
noncomputable section

@[simp] theorem axis_same (i : Idx) : axis i i = 1 := by simp [axis]
theorem axis_other {i j : Idx} (h : j ≠ i) : axis i j = 0 := by
  simp [axis, h]

def reflect (i : Idx) : V →ₗ[ℝ] V where
  toFun x j := if j = i then -x j else x j
  map_add' x y := by ext j; dsimp; split <;> ring
  map_smul' t x := by ext j; simp

theorem lorentz_reflect (i : Idx) : Lorentz (reflect i) := by
  intro x y
  unfold innerM
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [reflect, h]

theorem reflect_fixed {i : Idx} {v : V} (h : v i = 0) : reflect i v = v := by
  ext j
  by_cases hj : j = i <;> simp [reflect, hj, h]

def rotate : V →ₗ[ℝ] V where
  toFun x := ![x 0, x 3, x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' t x := by ext i; fin_cases i <;> rfl

def boost : V →ₗ[ℝ] V where
  toFun x := ![(5*x 0 + 3*x 1)/4, (3*x 0 + 5*x 1)/4, x 2, x 3]
  map_add' x y := by ext i; fin_cases i <;> simp [Matrix.cons_val] <;> ring
  map_smul' t x := by ext i; fin_cases i <;> simp [Matrix.cons_val] <;> ring

theorem lorentz_rotate : Lorentz rotate := by
  intro x y
  simp [innerM, sign, rotate, Fin.sum_univ_succ]
  ring

theorem lorentz_boost : Lorentz boost := by
  intro x y
  simp [innerM, sign, boost, Fin.sum_univ_succ]
  ring

theorem rotate_axes :
    rotate (axis 0) = axis 0 ∧ rotate (axis 1) = axis 2 ∧
    rotate (axis 2) = axis 3 ∧ rotate (axis 3) = axis 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [axis, rotate]

theorem boost_axes :
    boost (axis 0) = (5/4 : ℝ) • axis 0 + (3/4 : ℝ) • axis 1 ∧
    boost (axis 2) = axis 2 ∧ boost (axis 3) = axis 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [axis, boost]

structure Quad (Q : V → ℝ) : Prop where
  scale : ∀ (a : ℝ) x, Q (a • x) = a^2 * Q x
  para : ∀ x y, Q (x+y) + Q (x-y) = 2 * Q x + 2 * Q y

variable {Q : V → ℝ}

theorem Quad.zero (h : Quad Q) : Q 0 = 0 := by simpa using h.scale 0 0

theorem Quad.split (h : Quad Q) {i : Idx} (hr : ∀ z, Q (reflect i z) = Q z)
    {x : V} (hx : x i = 0) (a : ℝ) :
    Q (x + a • axis i) = Q x + a^2 * Q (axis i) := by
  have he : reflect i (x + a • axis i) = x - a • axis i := by
    ext j
    by_cases e : j = i
    · simp [e, reflect, hx]
    · simp [reflect, e, axis_other e]
  have hk := hr (x + a • axis i)
  rw [he] at hk
  linarith only [hk, h.para x (a • axis i), h.scale a (axis i)]

theorem Quad.time_zero (h : Quad Q) (hr : ∀ z, Q (reflect 1 z) = Q z)
    (hb : Q (boost (axis 0)) = Q (axis 0)) (hz : Q (axis 1) = 0) :
    Q (axis 0) = 0 := by
  have h0 : ((5/4 : ℝ) • axis 0) 1 = 0 := by
    simp [axis_other (show (1 : Idx) ≠ 0 from by decide)]
  rw [boost_axes.1, h.split hr h0, h.scale, hz] at hb
  linarith only [hb]

def Supported (s : Finset Idx) (x : V) := ∀ i, i ∉ s → x i = 0

theorem Supported.empty {x : V} (h : Supported ∅ x) : x = 0 := by
  ext i
  exact h i (by simp)

theorem Supported.drop {s : Finset Idx} {i : Idx} {x : V}
    (h : Supported (insert i s) x) : Supported s (x - x i • axis i) := by
  intro j hj
  by_cases e : j = i
  · simp [e]
  · simp [h j (by simp [e,hj]), axis_other e]

theorem Quad.vanish (h : Quad Q) (inv : ∀ L, Lorentz L → ∀ z, Q (L z) = Q z)
    (hz : Q (axis 1) = 0) (u : V) : Q u = 0 := by
  have ht := h.time_zero (inv _ (lorentz_reflect 1)) (inv _ lorentz_boost _) hz
  obtain ⟨_, a, b, _⟩ := rotate_axes
  have h2 := inv _ lorentz_rotate (axis 1)
  have h3 := inv _ lorentz_rotate (axis 2)
  rw [a, hz] at h2
  rw [b, h2] at h3
  have he (i : Idx) : Q (axis i) = 0 := by
    fin_cases i
    · exact ht
    · exact hz
    · exact h2
    · exact h3
  suffices ∀ s, Supported s u → Q u = 0 from this Finset.univ (by intro i hi; simp at hi)
  intro s
  induction s using Finset.induction_on generalizing u with
  | empty => intro hu; rw [hu.empty, h.zero]
  | @insert i s _ ih =>
    intro hu
    have hi : (u - u i • axis i) i = 0 := by simp
    have e := h.split (inv _ (lorentz_reflect i)) hi (u i)
    rw [sub_add_cancel, he, ih _ hu.drop] at e
    simpa using e

end
end FromAxioms.Lovelock

/-!
# Recovering a three-covector reading from its coordinate values

If a chosen component of u is nonzero, subtract multiples of u from
the other two covectors to clear that component. Reflection then splits
u into its part in the remaining hyperplane and its part on the chosen
axis. This works for null inputs as well as spacelike and timelike ones.
-/

namespace FromAxioms.Lovelock
noncomputable section

abbrev Reading := V → V → V → ℝ

structure Pattern (P : Reading) : Prop where
  quad : ∀ v w, Quad (fun u => P u v w)
  first : ∀ u v w, P u v w = P v u w
  last : ∀ u v w, P u v w = P u w v
  shear : ∀ u v w (a : ℝ), P (u + a • w) v w = P u v w
  inv : ∀ L, Lorentz L → ∀ u v w, P (L u) (L v) (L w) = P u v w

def Allowed (s : Finset Idx) (x : V) :=
  Supported s x ∨ ∃ j, j ∉ s ∧ x = axis j

variable {s : Finset Idx} {i : Idx} {u v w : V} {P : Reading}

theorem Allowed.drop (hv : Allowed (insert i s) v) (h : v i = 0) : Allowed s v := by
  rcases hv with hs | ⟨j,hj,rfl⟩
  · left; simpa [h] using hs.drop
  · exact Or.inr ⟨j, fun hh => hj (Finset.mem_insert_of_mem hh), rfl⟩

theorem Allowed.support (hu : Allowed (insert i s) u) (h : u i ≠ 0) :
    Supported (insert i s) u := by
  rcases hu with hs | ⟨j,hj,rfl⟩
  · exact hs
  · exact (h (axis_other (by intro he; subst j; simp at hj))).elim

theorem Allowed.clear (hv : Allowed (insert i s) v)
    (hu : Supported (insert i s) u) (h : u i ≠ 0) :
    ∃ a : ℝ, Allowed s (v + a • u) ∧ (v + a • u) i = 0 := by
  by_cases e : v i = 0
  · exact ⟨0, by simpa using hv.drop e, by simpa using e⟩
  have hs := hv.support e
  have hz : (v + (-v i / u i) • u) i = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h, add_neg_cancel]
  refine ⟨_, Allowed.drop (Or.inl ?_) hz, hz⟩
  intro j hj
  simp [hs j hj, hu j hj]

theorem Pattern.pivot (p : Pattern P) (hi : i ∉ s)
    (ih : ∀ a b c, Allowed s a → Allowed s b → Allowed s c → P a b c = 0)
    (hu : Allowed (insert i s) u) (hv : Allowed (insert i s) v)
    (hw : Allowed (insert i s) w) (h : u i ≠ 0) : P u v w = 0 := by
  have hs := hu.support h
  obtain ⟨a, ha, hvi⟩ := hv.clear hs h
  obtain ⟨b, hb, hwi⟩ := hw.clear hs h
  let y := v + a • u
  let z := w + b • u
  have he : P u v w = P u y z := by
    calc
      _ = P v w u := by rw [p.first, p.last v]
      _ = P y w u := (p.shear v w u a).symm
      _ = P w y u := p.first _ _ _
      _ = P z y u := (p.shear w y u b).symm
      _ = P u y z := by rw [p.last, p.first z, p.last u]
  rw [he]
  have hr (x : V) : P (reflect i x) y z = P x y z := by
    have hh := p.inv _ (lorentz_reflect i) x y z
    rwa [reflect_fixed (show y i = 0 from hvi), reflect_fixed (show z i = 0 from hwi)] at hh
  have hx : (u - u i • axis i) i = 0 := by simp
  have hspl := (p.quad y z).split hr hx (u i)
  rw [sub_add_cancel, ih _ y z (Or.inl hs.drop) ha hb,
    ih _ y z (Or.inr ⟨i,hi,rfl⟩) ha hb] at hspl
  simpa using hspl

theorem Pattern.recover (p : Pattern P)
    (h : ∀ i j k, P (axis i) (axis j) (axis k) = 0) (u v w : V) :
    P u v w = 0 := by
  have full (x : V) : Allowed Finset.univ x := Or.inl (by intro i hi; simp at hi)
  suffices ∀ s, Allowed s u → Allowed s v → Allowed s w → P u v w = 0 from
    this _ (full u) (full v) (full w)
  intro s
  induction s using Finset.induction_on generalizing u v w with
  | empty =>
    intro hu hv hw
    rcases hu with a | ⟨i,_,rfl⟩
    · rw [a.empty]; exact (p.quad _ _).zero
    rcases hv with b | ⟨j,_,rfl⟩
    · rw [b.empty, p.first]; exact (p.quad _ _).zero
    rcases hw with c | ⟨k,_,rfl⟩
    · rw [c.empty, p.last, p.first]; exact (p.quad _ _).zero
    exact h i j k
  | @insert i s hi ih =>
    intro hu hv hw
    by_cases a : u i = 0
    · by_cases b : v i = 0
      · by_cases c : w i = 0
        · exact ih _ _ _ (hu.drop a) (hv.drop b) (hw.drop c)
        · rw [p.last, p.first]; exact p.pivot hi ih hw hu hv c
      · rw [p.first]; exact p.pivot hi ih hv hu hw b
    · exact p.pivot hi ih hu hv hw a

theorem Pattern.repeat_outer (p : Pattern P) (x y : V) : P x y x = 0 := by
  simpa using (p.shear 0 y x 1).trans (p.quad y x).zero

theorem Pattern.repeat_first (p : Pattern P) (x y : V) : P x x y = 0 := by
  rw [p.last, p.repeat_outer]

theorem Pattern.repeat_last (p : Pattern P) (x y : V) : P x y y = 0 := by
  rw [p.first, p.repeat_outer]

theorem Pattern.time (p : Pattern P) (hz : P (axis 1) (axis 2) (axis 3) = 0) :
    P (axis 0) (axis 2) (axis 3) = 0 := by
  apply (p.quad _ _).time_zero _ _ hz
  · intro z
    have he := p.inv _ (lorentz_reflect 1) z (axis 2) (axis 3)
    rwa [reflect_fixed (show axis 2 1 = 0 by simp [axis]),
      reflect_fixed (show axis 3 1 = 0 by simp [axis])] at he
  · have he := p.inv _ lorentz_boost (axis 0) (axis 2) (axis 3)
    rwa [boost_axes.2.1, boost_axes.2.2] at he

/-- One purely spatial reading fixes the entire pattern. -/
theorem Pattern.vanish (p : Pattern P) (hz : P (axis 1) (axis 2) (axis 3) = 0)
    (u v w : V) : P u v w = 0 := by
  have h23 := p.time hz
  obtain ⟨a,b,c,d⟩ := rotate_axes
  have h13 := p.inv _ lorentz_rotate (axis 0) (axis 2) (axis 3)
  rw [a,c,d,h23,p.last] at h13
  have h12 := p.inv _ lorentz_rotate (axis 0) (axis 1) (axis 3)
  rw [a,b,d,h13,p.last] at h12
  rw [p.first] at h12 h13
  apply p.recover _ u v w
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [p.repeat_first, p.repeat_last, p.repeat_outer, p.first, p.last, h12, h13, h23, hz]

end
end FromAxioms.Lovelock

/-!
# Lorentz-equivariant responses on squares

The Gram determinant has the required exchange, scaling and shear
identities. Subtract its multiple fixed by the spatial coordinate triple.
The resulting reading vanishes by the frame argument.
-/

namespace FromAxioms.Lovelock
noncomputable section

theorem inner_comm (x y : V) : innerM x y = innerM y x := by
  unfold innerM
  apply Finset.sum_congr rfl
  intro i _; ring

theorem inner_add (x y z : V) : innerM (x+y) z = innerM x z + innerM y z := by
  simp [innerM, mul_add, add_mul, Finset.sum_add_distrib]

theorem inner_sub (x y z : V) : innerM (x-y) z = innerM x z - innerM y z := by
  simp [innerM, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem inner_smul (t : ℝ) (x y : V) : innerM (t • x) y = t * innerM x y := by
  simp only [innerM, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem inner_add_right (x y z : V) : innerM x (y+z) = innerM x y + innerM x z := by
  rw [inner_comm, inner_add, inner_comm y, inner_comm z]

theorem inner_sub_right (x y z : V) : innerM x (y-z) = innerM x y - innerM x z := by
  rw [inner_comm, inner_sub, inner_comm y, inner_comm z]

theorem inner_smul_right (t : ℝ) (x y : V) : innerM x (t • y) = t * innerM x y := by
  rw [inner_comm, inner_smul, inner_comm y]

def gram (u v w : V) : ℝ :=
  innerM u u * (innerM v v * innerM w w - (innerM v w)^2) +
    2 * innerM u v * innerM u w * innerM v w -
    (innerM u v)^2 * innerM w w - (innerM u w)^2 * innerM v v

theorem gram_pattern : Pattern gram where
  quad v w := by
    constructor
    · intro a x
      simp only [gram, inner_smul, inner_smul_right]
      ring
    · intro x y
      simp only [gram, inner_add, inner_sub, inner_add_right, inner_sub_right]
      ring
  first u v w := by unfold gram; rw [inner_comm v u]; ring
  last u v w := by unfold gram; rw [inner_comm w v]; ring
  shear u v w a := by
    simp only [gram, inner_add, inner_add_right, inner_smul, inner_smul_right]
    rw [inner_comm w u, inner_comm w v]
    ring
  inv L h u v w := by simp only [gram, h _ _]

theorem inner_axis (i j : Idx) : innerM (axis i) (axis j) = eta i j := by
  simp [innerM, eta, axis, Pi.single_apply, mul_ite, eq_comm]
  split <;> simp_all

theorem gram_unit : gram (axis 1) (axis 2) (axis 3) = 1 := by
  simp [gram, inner_axis, eta, sign]

theorem Quad.minus {Q R} (h : Quad Q) (g : Quad R) (a : ℝ) :
    Quad (fun x => Q x - a * R x) where
  scale b x := by rw [h.scale, g.scale]; ring
  para x y := by linear_combination h.para x y - a * g.para x y

theorem Pattern.classify {P} (h : Pattern P) (u v w : V) :
    P u v w = P (axis 1) (axis 2) (axis 3) * gram u v w := by
  let a := P (axis 1) (axis 2) (axis 3)
  have e : Pattern (fun x y z => P x y z - a * gram x y z) :=
    { quad := fun y z => (h.quad y z).minus (gram_pattern.quad y z) a
      first := fun x y z => by rw [h.first, gram_pattern.first]
      last := fun x y z => by rw [h.last, gram_pattern.last]
      shear := fun x y z t => by rw [h.shear, gram_pattern.shear]
      inv := fun L hl x y z => by rw [h.inv L hl, gram_pattern.inv L hl] }
  exact sub_eq_zero.mp (e.vanish (by simp [a,gram_unit]) u v w)

theorem tensor_quad (A : Tensor) : Quad (fun x => A x x) where
  scale b x := by simp [map_smul]; ring
  para x y := by simp only [map_add, map_sub, add_apply, sub_apply]; ring

theorem Law.pattern (A : Law) : Pattern (triple (fderiv ℝ A.F 0)) where
  quad v w := tensor_quad (fderiv ℝ A.F 0 (square v w))
  first := (A.rules 0).first
  last := (A.rules 0).last
  shear := (A.rules 0).shift
  inv _ hl := A.invariant hl

theorem metric_quad : Quad (fun x => innerM x x) where
  scale b x := by rw [inner_smul, inner_smul_right]; ring
  para x y := by
    simp only [inner_add, inner_sub, inner_add_right, inner_sub_right]
    ring

def Law.constant (A : Law) := A.F 0 (axis 1) (axis 1)

theorem Law.flat_diag (A : Law) (u : V) : A.F 0 u u = A.constant * innerM u u := by
  have h := (tensor_quad (A.F 0)).minus metric_quad A.constant
  apply sub_eq_zero.mp
  apply h.vanish _ _ u
  · intro L hl z
    have e := A.covariant L hl 0 0 0 z
    simp only [zero_smul] at e
    unfold Law.F
    rw [hl, e]
  · simp [Law.constant, inner_axis, eta, sign]

theorem Law.flat (A : Law) (u v : V) : A.F 0 u v = A.constant * innerM u v := by
  have e := A.flat_diag (u+v)
  simp only [map_add, add_apply, inner_add, inner_add_right,
    A.flat_diag, inner_comm v u] at e
  have h : A.F 0 v u = A.F 0 u v := A.symmetric _ _ _
  linarith only [e, h]

end
end FromAxioms.Lovelock
