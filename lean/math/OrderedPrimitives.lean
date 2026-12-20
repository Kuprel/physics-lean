import math.OrderedVolume

/-!
# Positive integration preserves quantitative three-row separation

The determinant of three increments can be evaluated by three scalar
mean value theorems, one in each row. For increasing arguments all
other increments contribute nonnegatively. Keeping just the second
half of a length-d interval after each sample supplies a uniform
lower bound, with no regularity hypothesis on the weight beyond the
displayed derivative identities.
-/
namespace Theory.OrderedVolume
noncomputable section
set_option autoImplicit false
open Set

def inc (F : ℝ → Row) (a b : ℝ) := F b - F a

structure Primitive (F G : ℝ → Row) (p : ℝ → ℝ) : Prop where
  zero : G 0 = 0
  rate : ∀ t v, HasDerivAt (fun s => dot (G s) v) (p t*dot (F t) v) t

variable {F G : ℝ → Row} {p : ℝ → ℝ} {a b c d e f T r m l : ℝ}

theorem Primitive.scalar (h : Primitive F G p) (hab : a ≤ b) (v : Row) :
    ∃ x ∈ Icc a b, dot (inc G a b) v = p x*(b-a)*dot (F x) v := by
  rcases hab.eq_or_lt with e|e
  · subst b
    exact ⟨a,⟨le_rfl,le_rfl⟩,by simp [dot,inc]⟩
  obtain ⟨x,hx,q⟩ := exists_hasDerivAt_eq_slope (fun s => dot (G s) v)
    (fun s => p s*dot (F s) v) e (fun s _ => (h.rate s v).continuousAt.continuousWithinAt)
    (fun s _ => h.rate s v)
  rw [eq_div_iff (sub_pos.mpr e).ne'] at q
  refine ⟨x,Ioo_subset_Icc_self hx,?_⟩
  simp only [inc,dot,Pi.sub_apply] at q ⊢
  linear_combination -q

theorem Primitive.volume (h : Primitive F G p) (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc c d, ∃ z ∈ Icc e f,
      det (inc G a b) (inc G c d) (inc G e f) =
        p x*(b-a)*(p y*(d-c))*(p z*(f-e))*det (F x) (F y) (F z) := by
  obtain ⟨x,hx,q⟩ := h.scalar hab (cross (inc G c d) (inc G e f))
  obtain ⟨y,hy,s⟩ := h.scalar hcd (cross (inc G e f) (F x))
  obtain ⟨z,hz,t⟩ := h.scalar hef (cross (F x) (F y))
  change det _ _ _ = _ * det _ _ _ at q s t
  refine ⟨x,hx,y,hy,z,hz,?_⟩
  rw [q,cycle (F x),s,cycle (F y),t,cycle (F z)]
  ring

theorem Primitive.positive (h : Primitive F G p) (w : ∀ x ∈ Icc 0 T, 0 ≤ p x)
    (k : Lower F T 0 0) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hde : d ≤ e) (hef : e ≤ f) (hf : f ≤ T) :
    0 ≤ det (inc G a b) (inc G c d) (inc G e f) := by
  obtain ⟨x,⟨u,v⟩,y,⟨s,t⟩,z,⟨i,j⟩,q⟩ := h.volume hab hcd hef
  rw [q]
  have kx := w x ⟨by linarith,by linarith⟩
  have ky := w y ⟨by linarith,by linarith⟩
  have kz := w z ⟨by linarith,by linarith⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg kx (sub_nonneg.mpr hab))
    (mul_nonneg ky (sub_nonneg.mpr hcd))) (mul_nonneg kz (sub_nonneg.mpr hef)))
    (k x y z (by linarith) (by linarith) (by linarith) (by linarith))

theorem trim {v w : Row} (lo : 0 ≤ det (inc G a c) v w) (hi : 0 ≤ det (inc G d b) v w) :
    det (inc G c d) v w ≤ det (inc G a b) v w := by
  simp only [inc,det,dot,Pi.sub_apply] at lo hi ⊢
  linarith

theorem trim₂ {u w : Row} (lo : 0 ≤ det u (inc G a c) w) (hi : 0 ≤ det u (inc G d b) w) :
    det u (inc G c d) w ≤ det u (inc G a b) w := by
  rw [cycle u] at lo hi
  rw [cycle u,cycle u]
  exact trim lo hi

theorem trim₃ {u v : Row} (lo : 0 ≤ det u v (inc G a c)) (hi : 0 ≤ det u v (inc G d b)) :
    det u v (inc G c d) ≤ det u v (inc G a b) := by
  rw [cycle u v] at lo hi
  rw [cycle u v,cycle u v]
  exact trim₂ lo hi

theorem Primitive.restrict (h : Primitive F G p) (w : ∀ x ∈ Icc 0 T, 0 ≤ p x)
    (k : Lower F T 0 0) (hr : 0 ≤ r) (ha : r ≤ a) (hb : a+r ≤ b)
    (hc : b+r ≤ c) (ht : c ≤ T) :
    det (inc G (r/2) r) (inc G (a+r/2) (a+r)) (inc G (b+r/2) (b+r)) ≤ det (G a) (G b) (G c) := by
  have e : det (G a) (G b) (G c) = det (inc G 0 a) (inc G a b) (inc G b c) := by
    rw [differences]
    simp only [inc,h.zero,sub_zero]
  rw [e]
  calc
    _ ≤ det (inc G 0 a) (inc G (a+r/2) (a+r)) (inc G (b+r/2) (b+r)) := by
      apply trim <;> apply h.positive w k <;> linarith
    _ ≤ det (inc G 0 a) (inc G a b) (inc G (b+r/2) (b+r)) := by
      apply trim₂ <;> apply h.positive w k <;> linarith
    _ ≤ _ := by
      apply trim₃ <;> apply h.positive w k <;> linarith

theorem Primitive.lift (h : Primitive F G p) (hl : 0 ≤ l) (w : ∀ x ∈ Icc 0 T, l ≤ p x)
    (k : Lower F T 0 0) (hr : 0 ≤ r) (hm : 0 ≤ m) (g : Lower F T (r/2) m) :
    Lower G T r ((l*(r/2))^3*m) := by
  intro a b c ha hb hc ht
  refine le_trans ?_ (h.restrict (fun x hx => hl.trans (w x hx)) k hr ha hb hc ht)
  obtain ⟨x,⟨u,v⟩,y,⟨s,t⟩,z,⟨i,j⟩,q⟩ := h.volume
    (show r/2 ≤ r by linarith) (show a+r/2 ≤ a+r by linarith) (show b+r/2 ≤ b+r by linarith)
  have kx := w x ⟨by linarith,by linarith⟩
  have ky := w y ⟨by linarith,by linarith⟩
  have kz := w z ⟨by linarith,by linarith⟩
  have bnd := g x y z u (by linarith) (by linarith) (by linarith)
  rw [q,show r-r/2 = r/2 by ring,show a+r-(a+r/2) = r/2 by ring,
    show b+r-(b+r/2) = r/2 by ring,pow_succ,sq]
  have ux := hl.trans kx
  have uy := hl.trans ky
  have uz := hl.trans kz
  gcongr

theorem Primitive.nonnegative (h : Primitive F G p) (w : ∀ x ∈ Icc 0 T, 0 ≤ p x)
    (k : Lower F T 0 0) : Lower G T 0 0 := by
  intro a b c ha hb hc ht
  simpa only [inc,h.zero,sub_zero,← differences] using
    h.positive w k (a := 0) le_rfl ha (c := a) le_rfl (d := b) (by linarith)
      (e := b) le_rfl (f := c) (by linarith) ht

end
end Theory.OrderedVolume
