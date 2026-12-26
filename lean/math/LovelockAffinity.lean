import Mathlib
import math.Irreducible

/-!
# Second metric derivatives at a point

Work in a Lorentz frame with vanishing first metric derivatives. The arrays
`q a b c d = ∂c ∂d g_ab` have two separate symmetries. We retain *all* these
arrays, including the freedom to change coordinates at cubic order. The
elementary arrays `square v w` span this whole space by polarization.
-/

namespace Theory.Lovelock
noncomputable section

abbrev Idx := Fin 4
abbrev V := Idx → ℝ
abbrev Matrix4 := Idx → V
abbrev Array4 := Idx → Idx → Matrix4
abbrev Tensor := V →L[ℝ] V →L[ℝ] ℝ

def axis (i : Idx) : V := Pi.single i 1

theorem axis_sum (v : V) : ∑ i, v i • axis i = v := by
  ext j
  simp [axis, Finset.sum_apply, Pi.single_apply]

def secondJets : Submodule ℝ Array4 where
  carrier := {q | (∀ a b c d, q a b c d = q b a c d) ∧
                  (∀ a b c d, q a b c d = q a b d c)}
  zero_mem' := by exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' := by
    intro q r h k
    exact ⟨fun a b c d => congrArg₂ (· + ·) (h.1 a b c d) (k.1 a b c d),
      fun a b c d => congrArg₂ (· + ·) (h.2 a b c d) (k.2 a b c d)⟩
  smul_mem' := by
    intro t q h
    exact ⟨fun a b c d => congrArg (t * ·) (h.1 a b c d),
      fun a b c d => congrArg (t * ·) (h.2 a b c d)⟩

abbrev Jet := ↥secondJets

def square (v w : V) : Jet :=
  ⟨fun a b c d => v a * v b * w c * w d,
    by constructor <;> intro a b c d <;> dsimp <;> ring⟩

theorem square_val (v w : V) (a b c d : Idx) :
    (square v w).val a b c d = v a * v b * w c * w d := rfl

theorem square_para (v w z : V) :
    square z (v+w) + square z (v-w) = square z v + square z v + (square z w + square z w) := by
  ext a b c d
  simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply, square_val]
  ring

theorem square_neg (v w : V) : square (-v) w = square v w := by
  ext a b c d
  simp [square_val]

/-- The two symmetric products, with both pairs polarized. -/
def mixed (v w x y : V) : Jet :=
  (1/4 : ℝ) • ((square (v+w) (x+y) - square v (x+y) - square w (x+y)) -
    (square (v+w) x - square v x - square w x) -
    (square (v+w) y - square v y - square w y))

theorem mixed_val (v w x y : V) (a b c d : Idx) :
    (mixed v w x y).val a b c d =
      (v a * w b * x c * y d + w a * v b * x c * y d +
       v a * w b * y c * x d + w a * v b * y c * x d) / 4 := by
  simp only [mixed, Submodule.coe_smul_of_tower, Submodule.coe_sub, Pi.sub_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, square_val]
  ring

theorem expand (q : Jet) :
    q = ∑ i, ∑ j, ∑ k, ∑ l, q.val i j k l • mixed (axis i) (axis j) (axis k) (axis l) := by
  ext a b c d
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mixed_val, axis, Pi.single_apply, ← mul_div_assoc, mul_add,
    add_div, Finset.sum_add_distrib]
  simp [mul_ite, ite_div]
  rw [← q.property.1 a b c d, ← q.property.1 a b d c, ← q.property.2 a b c d]
  ring

/-- Equality of linear maps can be checked on just the doubly diagonal arrays. -/
theorem jet_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L M : Jet →L[ℝ] E} (h : ∀ v w, L (square v w) = M (square v w)) (q : Jet) :
    L q = M q := by
  have aux (v w x y : V) : L (mixed v w x y) = M (mixed v w x y) := by
    simp only [mixed, map_smul, map_sub, h]
  rw [expand q]
  simp only [map_sum, map_smul, aux]

end
end Theory.Lovelock

/-!
# Natural metric tensors of order at most two

These are local, contravariant tensors, tested against covectors in an
orthonormal frame in which ∂g vanishes at the point. In such coordinates
the connection vanishes there. The free Taylor coefficients are exactly
the second derivatives `q` and the third derivatives `r` with the symmetries
below. Along coordinate i the velocity of (g, ∂g, ∂²g) is (0, qᵢ, rᵢ).
Thus `conserved` is the ordinary covariant divergence at the point.

We use two consequences of naturality. A change of coordinates tangent
to the identity with zero quadratic part adds the symmetrization of its
lowered cubic coefficient to q. A linear change of orthonormal frame acts
on all four covector factors of a square. For this second test it suffices
to require covariance on scalar multiples of squares, including zero.

For the derivative-symmetry argument see A. Navarro and J. Navarro,
*Lovelock's theorem revisited*, arXiv:1005.2386. Here we polarize on
covectors and use a dimension argument with five linear functionals.
-/

namespace Theory.Lovelock
noncomputable section

def sign (i : Idx) : ℝ := if i = 0 then -1 else 1
def eta : Matrix4 := fun i j => if i = j then sign i else 0
def innerM (x y : V) : ℝ := ∑ i, sign i * x i * y i

def Lorentz (L : V →ₗ[ℝ] V) : Prop := ∀ x y, innerM (L x) (L y) = innerM x y

abbrev Data := Matrix4 × (Idx → Matrix4) × Jet
def normal (q : Jet) : Data := (eta, 0, q)
def slice (q : Jet) (i c a b : Idx) := q.val a b c i

def Cubic (C : Array4) : Prop :=
  (∀ a b c d, C a b c d = C a c b d) ∧ (∀ a b c d, C a b c d = C a b d c)

def Third (r : Idx → Jet) : Prop :=
  ∀ i a b c d, (r i).val a b c d = (r d).val a b c i

structure Law where
  value : Data → Tensor
  smooth : ∀ q, ContDiffAt ℝ 2 value (normal q)
  symmetric : ∀ q x y, value (normal q) x y = value (normal q) y x
  cubic : ∀ q p C, Cubic C →
    (∀ a b c d, p.val a b c d = q.val a b c d + C a b c d + C b a c d) →
    value (normal p) = value (normal q)
  covariant : ∀ L, Lorentz L → ∀ (t : ℝ) v w u,
    value (normal (t • square (L v) (L w))) (L u) (L u) =
    value (normal (t • square v w)) u u
  conserved : ∀ q r, Third r → ∀ u,
    ∑ i, fderiv ℝ value (normal q) (0, slice q i, r i) u (axis i) = 0

def Law.F (A : Law) (q : Jet) := A.value (normal q)

theorem Law.regular (A : Law) : ContDiff ℝ 2 A.F := by
  have h : ContDiff ℝ 2 normal := by unfold normal; fun_prop
  exact contDiff_iff_contDiffAt.mpr fun q => (A.smooth q).comp q h.contDiffAt

theorem Law.first (A : Law) (q h : Jet) :
    fderiv ℝ A.F q h = fderiv ℝ A.value (normal q) (0, 0, h) := by
  have hn : HasFDerivAt normal
      ((0 : Jet →L[ℝ] Matrix4).prod ((0 : Jet →L[ℝ] (Idx → Matrix4)).prod
        (ContinuousLinearMap.id ℝ Jet))) q := by
    exact (hasFDerivAt_const eta q).prodMk
      ((hasFDerivAt_const (0 : Idx → Matrix4) q).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun (((A.smooth q).differentiableAt (by decide)).hasFDerivAt.comp
    q hn).fderiv h

/-- Subtract the divergence for the same second jet and zero third jet.
All contributions from the first derivatives of the metric cancel. -/
theorem Law.transverse (A : Law) (q : Jet) (u v w : V) :
    fderiv ℝ A.F q (square v w) u w = 0 := by
  let r : Idx → Jet := fun i => w i • square v w
  have hr : Third r := by
    intro i a b c d
    simp only [r, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, square_val]
    ring
  have diff (i : Idx) :
      ((0, slice q i, r i) : Data) - (0, slice q i, (0 : Idx → Jet) i) = (0, 0, r i) := by
    simp [Prod.mk_sub_mk]
  have h := congrArg₂ (· - ·) (A.conserved q r hr u)
    (A.conserved q 0 (by intro i a b c d; rfl) u)
  rw [← Finset.sum_sub_distrib, sub_zero] at h
  calc
    _ = fderiv ℝ A.F q (square v w) u (∑ i, w i • axis i) := by rw [axis_sum]
    _ = ∑ i, fderiv ℝ A.F q (r i) u (axis i) := by
      simp [r, map_sum]
    _ = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro i _
      rw [A.first, ← diff i, map_sub]
      rfl

theorem Law.chart (A : Law) (q : Jet) (v w : V) (t s : ℝ) :
    A.F (q + s • square (v + t • w) w) = A.F (q + s • square v w) := by
  let C : Array4 := fun a b c d => s * (t * v a + t^2 / 2 * w a) * w b * w c * w d
  apply A.cubic _ _ C
  · constructor <;> intro a b c d <;> dsimp [C] <;> ring
  intro a b c d
  simp only [C, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, square_val]
  ring

end
end Theory.Lovelock

/-!
# Exchanging the three pairs of indices

A linear response to second metric derivatives has six indices. Contract
each symmetric pair against two copies of a covector. Transversality and
the freedom to change charts give two shear identities. The parallelogram
law turns each into an exchange of pairs.
-/

namespace Theory.Lovelock
noncomputable section

theorem exchange (Q : V → V → ℝ)
    (neg : ∀ x y, Q (-x) y = Q x y)
    (zero : ∀ y, Q 0 y = 0)
    (para : ∀ x y z, Q x (y+z) + Q x (y-z) = Q x y + Q x y + (Q x z + Q x z))
    (shear : ∀ x y (t : ℝ), Q (x + t • y) y = Q x y) (x y : V) :
    Q x y = Q y x := by
  have diag (a : V) : Q a a = 0 := by simpa [zero] using shear 0 a 1
  have ha : Q x (x+y) = Q y (x+y) := by
    have h := shear x (x+y) (-1)
    rw [neg_one_smul, show x + -(x+y) = -y by abel, neg] at h
    exact h.symm
  have hs : Q x (x-y) = Q y (x-y) := by
    have h := shear x (x-y) (-1)
    rw [neg_one_smul, show x + -(x-y) = y by abel] at h
    exact h.symm
  linarith only [para x x y, para y x y, diag x, diag y, ha, hs]

abbrev Response := Jet →L[ℝ] Tensor

structure Rules (D : Response) : Prop where
  symm : ∀ q u v, D q u v = D q v u
  transverse : ∀ u v w, D (square v w) u w = 0
  chart : ∀ v w (t : ℝ), D (square (v + t • w) w) = D (square v w)

def triple (D : Response) (u v w : V) := D (square v w) u u

variable {D : Response}

theorem Rules.shift (h : Rules D) (u v w : V) (t : ℝ) :
    triple D (u + t • w) v w = triple D u v w := by
  have hw : D (square v w) w u = 0 := by rw [h.symm, h.transverse]
  simp [triple, map_add, map_smul, h.transverse, hw]

theorem triple_para (D : Response) (u v w z : V) :
    triple D u v (w+z) + triple D u v (w-z) =
    triple D u v w + triple D u v w + (triple D u v z + triple D u v z) := by
  have e := congrArg (fun p => D p u u) (square_para w z v)
  simpa [triple] using e

theorem Rules.last (h : Rules D) (u v w : V) : triple D u v w = triple D u w v := by
  apply exchange (triple D u) _ _ (triple_para D u) _ v w
  · intro x y; rw [triple, square_neg]; rfl
  · intro y
    have e : square 0 y = 0 := by ext; simp [square_val]
    simp [triple, e]
  · intro x y t; rw [triple, h.chart]; rfl

theorem Rules.outer (h : Rules D) (u v w : V) : triple D u v w = triple D w v u := by
  apply exchange (fun a b => triple D a v b) _ _ (fun x => triple_para D x v)
    (fun x y => h.shift x v y) u w
  · intro x y; simp [triple]
  · intro y; simp [triple]

theorem Rules.first (h : Rules D) (u v w : V) : triple D u v w = triple D v u w := by
  rw [h.last, h.outer, h.last v]

theorem polar_tensor {A B : Tensor}
    (ha : ∀ x y, A x y = A y x) (hb : ∀ x y, B x y = B y x)
    (h : ∀ u, A u u = B u u) : A = B := by
  ext u v
  have he := h (u + v)
  simp only [map_add, add_apply] at he
  linarith only [he, h u, h v, ha u v, hb u v]

theorem Rules.swap (h : Rules D) (v w : V) : D (square v w) = D (square w v) :=
  polar_tensor (h.symm _) (h.symm _) (fun u => h.last u v w)

end
end Theory.Lovelock

/-!
# The first and second derivatives obey the same exchange rules

Differentiate only along admissible metric jets. Smoothness is used both
to differentiate the identities and to commute the mixed derivatives.
-/

namespace Theory.Lovelock
noncomputable section

-- Supply the standard operator norm explicitly for this iterated map space.
scoped instance responseGroup : NormedAddCommGroup Response :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Jet) (F := Tensor) (σ₁₂ := RingHom.id ℝ)

scoped instance responseSpace : NormedSpace ℝ Response :=
  ContinuousLinearMap.toNormedSpace (E := Jet) (F := Tensor) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem along {f : Jet → E} (hf : Differentiable ℝ f) (q h : Jet) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (q + s • h)) (fderiv ℝ f (q + t • h) h) t := by
  have H : HasDerivAt (fun s : ℝ => q + s • h) h t := by
    simpa using ((hasDerivAt_id' t).smul_const h).const_add q
  exact (hf _).hasFDerivAt.comp_hasDerivAt t H

theorem along_zero {f : Jet → E} (hf : Differentiable ℝ f) (q h : Jet) :
    HasDerivAt (fun s : ℝ => f (q + s • h)) (fderiv ℝ f q h) 0 := by
  simpa using along hf q h 0

theorem fixedArg {f : ℝ → E →L[ℝ] G} {b : E →L[ℝ] G} {t : ℝ}
    (hf : HasDerivAt f b t) (x : E) :
    HasDerivAt (fun s => f s x) (b x) t := by
  simpa using hf.clm_apply (hasDerivAt_const t x)

theorem sameDeriv {f g : ℝ → E} {a b : E} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (he : ∀ t, f t = g t) : a = b :=
  hf.unique (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall he))

theorem Law.diff (A : Law) : Differentiable ℝ A.F :=
  A.regular.differentiable (by decide)

theorem Law.diff₂ (A : Law) : Differentiable ℝ (fderiv ℝ A.F) :=
  (A.regular.fderiv_right (m := 1) (by decide)).differentiable (by decide)

theorem Law.alongF (A : Law) (q h : Jet) :
    HasDerivAt (fun t : ℝ => A.F (q + t • h)) (fderiv ℝ A.F q h) 0 :=
  along_zero (E := Tensor) (f := A.F) A.diff q h

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem Law.alongD (A : Law) (q h : Jet) :
    HasDerivAt (fun t : ℝ => fderiv ℝ A.F (q + t • h)) (fderiv ℝ (fderiv ℝ A.F) q h) 0 :=
  along_zero (E := Response) (f := fderiv ℝ A.F) A.diff₂ q h

theorem Law.rules (A : Law) (q : Jet) : Rules (fderiv ℝ A.F q) where
  symm h u v := by
    have e := A.alongF q h
    exact sameDeriv (fixedArg (fixedArg e u) v) (fixedArg (fixedArg e v) u)
      (fun _ => A.symmetric _ u v)
  transverse := A.transverse q
  chart v w t := sameDeriv (E := Tensor)
    (A.alongF q (square (v + t • w) w)) (A.alongF q (square v w)) (A.chart q v w t)

abbrev Hessian := Jet →L[ℝ] Response
def Law.H (A : Law) (q : Jet) : Hessian := fderiv ℝ (fderiv ℝ A.F) q

set_option backward.isDefEq.respectTransparency false in
theorem Law.hessian_rules (A : Law) (q k : Jet) : Rules (A.H q k) where
  symm h u v := by
    have e := fixedArg (E := Jet) (G := Tensor) (A.alongD q k) h
    exact sameDeriv (fixedArg (fixedArg e u) v) (fixedArg (fixedArg e v) u)
      (fun _ => (A.rules _).symm h u v)
  transverse u v w := by
    have e := fixedArg (E := Jet) (G := Tensor) (A.alongD q k) (square v w)
    exact sameDeriv (fixedArg (fixedArg e u) w) (hasDerivAt_const _ (0 : ℝ))
      (fun _ => A.transverse _ u v w)
  chart v w t := by
    have e := A.alongD q k
    exact sameDeriv (E := Tensor)
      (fixedArg (E := Jet) (G := Tensor) e (square (v + t • w) w))
      (fixedArg (E := Jet) (G := Tensor) e (square v w)) (fun _ => (A.rules _).chart v w t)

theorem Law.mixed_derivatives (A : Law) (q k h : Jet) : A.H q k h = A.H q h k :=
  (A.regular.contDiffAt.isSymmSndFDerivAt (by simp)).eq k h

theorem Law.invariant (A : Law) {L} (hl : Lorentz L) (u v w : V) :
    triple (fderiv ℝ A.F 0) (L u) (L v) (L w) = triple (fderiv ℝ A.F 0) u v w := by
  apply sameDeriv (fixedArg (fixedArg (A.alongF 0 (square (L v) (L w))) (L u)) (L u))
    (fixedArg (fixedArg (A.alongF 0 (square v w)) u) u)
  intro t
  simp only [zero_add]
  exact A.covariant L hl t v w u

end
end Theory.Lovelock

/-!
# The dimension obstruction in Lovelock's theorem

If one diagonal contraction of the second derivative were nonzero,
each of its five covectors could be separated from the other four by
a linear functional. This would give five independent covectors in
dimension four. No index enumeration of the ten-slot tensor is needed.
-/

namespace Theory.Lovelock
noncomputable section

theorem no_five (v : Fin 5 → V)
    (h : ∀ i, ∃ f : V →L[ℝ] ℝ, f (v i) ≠ 0 ∧ ∀ j, j ≠ i → f (v j) = 0) : False := by
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨f, hn, hz⟩ := h i
    have he := congrArg f hc
    rw [map_sum, map_zero, Finset.sum_eq_single i] at he
    · rw [map_smul, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_right hn
    · intro j _ hj; rw [map_smul, hz j hj, smul_zero]
    · simp
  have hc := hi.fintype_card_le_finrank
  simp [V, Idx] at hc

variable (B : Jet → Response) (h : ∀ k, Rules (B k))
  (comm : ∀ k l, B k l = B l k)

def probe (u v w x y : V) : V →L[ℝ] ℝ := B (square x y) (square v w) u

include h comm in
theorem probe_zero (u v w x y : V) :
    probe B u v w x y v = 0 ∧ probe B u v w x y w = 0 ∧
    probe B u v w x y x = 0 ∧ probe B u v w x y y = 0 := by
  unfold probe
  refine ⟨?_, (h _).transverse _ _ _, ?_, ?_⟩
  · rw [(h _).swap, (h _).transverse]
  · rw [comm, (h _).swap, (h _).transverse]
  · rw [comm, (h _).transverse]

include h comm in
theorem five_zero (u v w x y : V) : triple (B (square x y)) u v w = 0 := by
  by_contra he
  have he' : triple (B (square v w)) u x y ≠ 0 := by
    unfold triple; rw [comm]; exact he
  apply no_five ![u, v, w, x, y]
  intro i
  fin_cases i
  · refine ⟨probe B u v w x y, he, ?_⟩
    obtain ⟨a,b,c,d⟩ := probe_zero B h comm u v w x y
    intro j; fin_cases j <;> simp [a,b,c,d]
  · have hv := ((h _).first u v w).symm.trans_ne he
    refine ⟨probe B v u w x y, hv, ?_⟩
    obtain ⟨a,b,c,d⟩ := probe_zero B h comm v u w x y
    intro j; fin_cases j <;> simp [a,b,c,d]
  · have hw := ((h _).outer u v w).symm.trans_ne he
    refine ⟨probe B w v u x y, hw, ?_⟩
    obtain ⟨a,b,c,d⟩ := probe_zero B h comm w v u x y
    intro j; fin_cases j <;> simp [a,b,c,d]
  · have hx := ((h _).first u x y).symm.trans_ne he'
    refine ⟨probe B x u y v w, hx, ?_⟩
    obtain ⟨a,b,c,d⟩ := probe_zero B h comm x u y v w
    intro j; fin_cases j <;> simp [a,b,c,d]
  · have hy := ((h _).outer u x y).symm.trans_ne he'
    refine ⟨probe B y x u v w, hy, ?_⟩
    obtain ⟨a,b,c,d⟩ := probe_zero B h comm y x u v w
    intro j; fin_cases j <;> simp [a,b,c,d]

include h comm in
theorem dimension_four (k l : Jet) : B k l = 0 := by
  have hs (j : Jet) (a b : V) (hz : ∀ z, B j (square a b) z z = 0) :
      B j (square a b) = 0 :=
    polar_tensor ((h j).symm _) (fun _ _ => rfl) hz
  have row (a b : V) (p : Jet) : B (square a b) p = 0 := by
    apply jet_ext (E := Tensor) (M := 0) _ p
    exact fun v w => hs _ v w (fun u => five_zero B h comm u v w a b)
  apply jet_ext (E := Tensor) (M := 0) _ l
  intro v w
  rw [comm]
  exact row v w k

end
end Theory.Lovelock

/-!
# Affinity in the second derivatives of the metric

The derivative of the response vanishes by the five-covector obstruction.
Integrate twice along the segment from the flat second jet to q. Neither
polynomiality nor a proposed form of the curvature dependence is assumed.
-/

namespace Theory.Lovelock
noncomputable section

theorem Law.hessian_zero (A : Law) (q h k : Jet) : A.H q h k = 0 :=
  dimension_four (A.H q) (A.hessian_rules q) (A.mixed_derivatives q) h k

theorem integrate_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {b : E} (h : ∀ t, HasDerivAt f b t) (t : ℝ) :
    f t = f 0 + t • b := by
  have hz (s : ℝ) : HasDerivAt (fun r : ℝ => f r - r • b) 0 s := by
    simpa using! (h s).sub ((hasDerivAt_id' s).smul_const b)
  have e := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  exact sub_eq_iff_eq_add.mp (by simpa using e)

/-- If the derivative of D along q vanishes at q, then D(tq) q does not depend on t. -/
theorem slope_constant {J G : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : J → J →L[ℝ] G} (hD : Differentiable ℝ D) (q : J) (h : ∀ p, fderiv ℝ D p q q = 0) (t : ℝ) :
    D (t • q) q = D 0 q := by
  have hz (s : ℝ) : HasDerivAt (fun s : ℝ => D (s • q) q) 0 s := by
    have H : HasDerivAt (fun s : ℝ => s • q) q s := by simpa using (hasDerivAt_id' s).smul_const q
    have e := ((hD (s • q)).hasFDerivAt.comp_hasDerivAt s H).clm_apply (hasDerivAt_const s q)
    simpa [h] using e
  have he := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0
  simpa only [zero_smul] using he

theorem jet_slope {D : Jet → Jet →L[ℝ] Tensor} (hD : Differentiable ℝ D) (q : Jet) (h : ∀ p, fderiv ℝ D p q q = 0) (t : ℝ) :
    D (t • q) q = D 0 q := slope_constant (J := Jet) (G := Tensor) (D := D) hD q h t

theorem Law.slope (A : Law) (q : Jet) (t : ℝ) :
    fderiv ℝ A.F (t • q) q = fderiv ℝ A.F 0 q :=
  jet_slope A.diff₂ q (fun p => A.hessian_zero p q q) t

/-- The affine formula holds on every second jet with both pair symmetries. -/
theorem Law.affine (A : Law) (q : Jet) : A.F q = A.F 0 + fderiv ℝ A.F 0 q := by
  let f := fun s : ℝ => A.F (s • q)
  have hd (s : ℝ) : HasDerivAt f (fderiv ℝ A.F 0 q) s := by
    have h := along (E := Tensor) (f := A.F) A.diff 0 q s
    simpa only [zero_add, A.slope] using h
  simpa only [f, zero_smul, one_smul] using
    integrate_constant (E := Tensor) (f := f) (b := fderiv ℝ A.F 0 q) hd 1

end
end Theory.Lovelock
