import FromAxioms.LovelockFrame

/-!
# The Einstein tensor in a normal frame

In coordinates with g = η and ∂g = 0, lowering the first index of the
connection and differentiating the Christoffel formula leaves just the
second derivatives of the metric. The sign and index order here agree
with `HarmonicGauge.curvature`. We calculate the Ricci and scalar
contractions before identifying the invariant from the frame argument.
-/

namespace FromAxioms.Lovelock
noncomputable section

/-- ∂ₖΓᵢⱼₗ with the first index lowered at the point. -/
def dGamma (q : Jet) (i j l k : Idx) :=
  (q.val i l j k + q.val i j l k - q.val j l i k) / 2

def riemann (q : Jet) (i j k l : Idx) :=
  dGamma q i j l k - dGamma q i j k l

theorem riemann_formula (q : Jet) (i j k l : Idx) :
    riemann q i j k l =
      (q.val i l j k + q.val j k i l - q.val j l i k - q.val i k j l) / 2 := by
  unfold riemann dGamma
  rw [q.property.2 i j l k]
  ring

def ricci (q : Jet) (j l : Idx) := ∑ i, sign i * riemann q i j i l
def scalar (q : Jet) := ∑ j, sign j * ricci q j j
def einstein (q : Jet) (j l : Idx) := ricci q j l - scalar q * eta j l / 2

theorem ricci_square (v w : V) (j l : Idx) :
    ricci (square v w) j l =
      (innerM v w * (v l * w j + v j * w l) - innerM w w * (v j * v l)
       - innerM v v * (w j * w l)) / 2 := by
  simp only [ricci, riemann_formula, square_val, innerM, Finset.sum_mul,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem scalar_square (v w : V) :
    scalar (square v w) = (innerM v w)^2 - innerM v v * innerM w w := by
  calc
    _ = innerM v w * innerM v w -
        (innerM w w * innerM v v + innerM v v * innerM w w) / 2 := by
      unfold scalar
      conv_rhs =>
        arg 1; arg 2; unfold innerM
      conv_rhs =>
        arg 2; arg 1; arg 1; arg 2; unfold innerM
      conv_rhs =>
        arg 2; arg 1; arg 2; arg 2; unfold innerM
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ricci_square]
      ring
    _ = _ := by ring

theorem sign_sq (i : Idx) : sign i * sign i = 1 := by
  unfold sign; split <;> norm_num

theorem axis_inner (i : Idx) (v : V) : innerM (axis i) v = sign i * v i := by
  simp [innerM, axis, Pi.single_apply, mul_ite]

theorem lower_eta (j l : Idx) : sign j * sign l * eta j l = eta j l := by
  by_cases h : j = l
  · rw [h, sign_sq, one_mul]
  · simp [eta, h]

/-- Polarization identifies the Gram determinant with twice the
Einstein tensor with both indices raised. -/
theorem gram_polar (v w : V) (j l : Idx) :
    gram (axis j + axis l) v w - gram (axis j) v w - gram (axis l) v w =
    4 * (sign j * sign l * einstein (square v w) j l) := by
  rw [einstein, ricci_square, scalar_square, mul_sub (sign j * sign l),
    ← mul_div_assoc, ← mul_div_assoc (sign j * sign l), mul_left_comm (sign j * sign l) _ (eta j l), lower_eta]
  simp only [gram, inner_add, inner_add_right, inner_comm (axis l) (axis j), inner_axis]
  simp only [axis_inner]
  ring

/-- The normalization is read from one spatial component of the derivative. -/
def Law.coupling (A : Law) :=
  2 * triple (fderiv ℝ A.F 0) (axis 1) (axis 2) (axis 3)

theorem Law.on_square (A : Law) (v w : V) (j l : Idx) :
    fderiv ℝ A.F 0 (square v w) (axis j) (axis l) =
      A.coupling * (sign j * sign l * einstein (square v w) j l) := by
  let c := triple (fderiv ℝ A.F 0) (axis 1) (axis 2) (axis 3)
  have e (x : V) : fderiv ℝ A.F 0 (square v w) x x = c * gram x v w :=
    A.pattern.classify x v w
  have h := e (axis j + axis l)
  simp only [map_add, add_apply, e] at h
  rw [(A.rules 0).symm _ (axis l) (axis j)] at h
  change _ = (2 * c) * _
  linear_combination (h + c * gram_polar v w j l) / 2

theorem riemann_add (q r : Jet) (i j k l : Idx) :
    riemann (q+r) i j k l = riemann q i j k l + riemann r i j k l := by
  simp only [riemann_formula, Submodule.coe_add, Pi.add_apply]
  ring

theorem riemann_smul (a : ℝ) (q : Jet) (i j k l : Idx) :
    riemann (a • q) i j k l = a * riemann q i j k l := by
  simp only [riemann_formula, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  ring

theorem einstein_add (q r : Jet) (j l : Idx) :
    einstein (q+r) j l = einstein q j l + einstein r j l := by
  simp only [einstein, scalar, ricci, riemann_add, mul_add, Finset.sum_add_distrib]
  ring

theorem einstein_smul (a : ℝ) (q : Jet) (j l : Idx) :
    einstein (a • q) j l = a * einstein q j l := by
  have hr (x y : Idx) : ricci (a • q) x y = a * ricci q x y := by
    simp only [ricci, riemann_smul, mul_left_comm _ a, ← Finset.mul_sum]
  simp only [einstein, scalar, hr, mul_left_comm _ a, ← Finset.mul_sum]
  ring

theorem Law.linear (A : Law) (q : Jet) (j l : Idx) :
    fderiv ℝ A.F 0 q (axis j) (axis l) =
     A.coupling * (sign j * sign l * einstein q j l) := by
  let L : Jet →ₗ[ℝ] ℝ :=
    { toFun := fun p => fderiv ℝ A.F 0 p (axis j) (axis l)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let R : Jet →ₗ[ℝ] ℝ :=
    { toFun := fun p => A.coupling * (sign j * sign l * einstein p j l)
      map_add' := by intros; simp [einstein_add, mul_add]
      map_smul' := by intros; simp [einstein_smul]; ring }
  exact jet_ext (L := L.toContinuousLinearMap) (M := R.toContinuousLinearMap)
    (fun v w => A.on_square v w j l) q

/-- Components after lowering both indices with the metric at the point. -/
def Law.lower (A : Law) (q : Jet) (j l : Idx) :=
  sign j * sign l * A.F q (axis j) (axis l)

/-- Four-dimensional Lovelock uniqueness, in an orthonormal normal frame.
The constants are independent of the point's second metric derivatives.
No restriction on the Ricci or Weyl tensor was made. -/
theorem Law.lovelock (A : Law) (q : Jet) (j l : Idx) :
    A.lower q j l = A.constant * eta j l + A.coupling * einstein q j l := by
  unfold Law.lower
  rw [A.affine, add_apply, add_apply, A.flat, inner_axis, A.linear]
  have h : sign j * sign l * (sign j * sign l) = 1 := by
    rw [mul_mul_mul_comm, sign_sq, sign_sq, one_mul]
  rw [mul_add, mul_left_comm _ A.constant, lower_eta, mul_left_comm _ A.coupling,
      ← mul_assoc (sign j * sign l) (sign j * sign l), h, one_mul]

theorem einstein_zero (j l : Idx) : einstein 0 j l = 0 := by
  simpa using einstein_smul 0 0 j l

theorem unit_response : einstein (square (axis 2) (axis 3)) 1 1 = 1 / 2 := by
  rw [einstein, ricci_square, scalar_square]
  simp only [inner_axis]
  simp [eta, sign, axis]
  norm_num

/-- In particular the coefficients are unique, including for the zero law. -/
theorem Law.unique_coefficients (A : Law) :
    ∃! c : ℝ × ℝ, ∀ q j l, A.lower q j l = c.1 * eta j l + c.2 * einstein q j l := by
  refine ⟨(A.constant, A.coupling), A.lovelock, ?_⟩
  rintro ⟨a,b⟩ h
  have h0 := (h 0 1 1).symm.trans (A.lovelock 0 1 1)
  have h1 := (h (square (axis 2) (axis 3)) 1 1).symm.trans
    (A.lovelock (square (axis 2) (axis 3)) 1 1)
  simp [einstein_zero, unit_response, eta, sign] at h0 h1
  exact Prod.ext h0 (by dsimp; linarith only [h0, h1])

end
end FromAxioms.Lovelock

/-!
# A formulation using changes of frame and ordinary derivatives

A metric with prescribed second and third derivatives can be tested on
the cubic Taylor polynomial at the origin. `taylor` records its value,
gradient and second derivatives along one coordinate axis. For a natural
operator of order at most two, its divergence at the point sees no higher
Taylor coefficients.

Between orthonormal coordinates with vanishing connection at the origin,
the linear part acts on covectors by a Lorentz transformation, the quadratic
part vanishes, and the free cubic coefficient contributes twice its part
symmetric in the metric indices. `Natural` imposes this transformation law
on all inputs, with conservation expressed as ordinary derivatives.
-/

namespace FromAxioms.Lovelock
noncomputable section

/-- Apply the same linear change of coframe in all four slots. -/
def transform (L : V →ₗ[ℝ] V) (q : Jet) (a b c d : Idx) : ℝ :=
  ∑ l, ∑ k, ∑ j, ∑ i, L (axis i) a * L (axis j) b * L (axis k) c * L (axis l) d *
    q.val i j k l

theorem transform_id (q : Jet) (a b c d : Idx) :
    transform LinearMap.id q a b c d = q.val a b c d := by
  simp [transform, axis, Pi.single_apply, ite_mul, mul_ite]

theorem axis_expansion (L : V →ₗ[ℝ] V) (v : V) (a : Idx) :
    L v a = ∑ i, L (axis i) a * v i := by
  have e := congrArg (fun x => L x a) (axis_sum v).symm
  simpa [map_sum, Finset.sum_apply, mul_comm] using e

theorem transform_square (L : V →ₗ[ℝ] V) (t : ℝ) (v w : V) (a b c d : Idx) :
    transform L (t • square v w) a b c d = (t • square (L v) (L w)).val a b c d := by
  simp only [transform, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, square_val]
  rw [axis_expansion L v a, axis_expansion L v b, axis_expansion L w c, axis_expansion L w d]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

def section2 (q : Jet) (i : Idx) : Matrix4 := fun a b => q.val a b i i

def taylor (q : Jet) (r : Idx → Jet) (i : Idx) (t : ℝ) : Data :=
  (eta + (t^2/2) • section2 q i + (t^3/6) • section2 (r i) i,
   t • slice q i + (t^2/2) • slice (r i) i, q + t • r i)

theorem taylor_zero (q : Jet) (r : Idx → Jet) (i : Idx) : taylor q r i 0 = normal q := by
  simp [taylor, normal]

theorem taylor_deriv (q : Jet) (r : Idx → Jet) (i : Idx) :
    HasDerivAt (taylor q r i) (0, slice q i, r i) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have h₂ : HasDerivAt (fun t : ℝ => t^2 / 2) 0 0 := by
    simpa using! (ht.pow 2).div_const 2
  have h₃ : HasDerivAt (fun t : ℝ => t^3 / 6) 0 0 := by
    simpa using! (ht.pow 3).div_const 6
  have hg := ((h₂.smul_const (section2 q i)).const_add eta).add
    (h₃.smul_const (section2 (r i) i))
  have hd := (ht.smul_const (slice q i)).add (h₂.smul_const (slice (r i) i))
  have he := (ht.smul_const (r i)).const_add q
  simpa using! hg.prodMk (hd.prodMk he)

/-- Local hypotheses for a natural, symmetric, divergence-free tensor. -/
structure Natural where
  value : Data → Tensor
  smooth : ∀ q, ContDiffAt ℝ 2 value (normal q)
  symmetric : ∀ q x y, value (normal q) x y = value (normal q) y x
  coordinate : ∀ (q p : Jet) L, Lorentz L → ∀ C, Cubic C →
    (∀ a b c d, p.val a b c d = transform L q a b c d + C a b c d + C b a c d) →
    ∀ x y, value (normal p) (L x) (L y) = value (normal q) x y
  divergence : ∀ q r, Third r → ∀ u,
    ∑ i, deriv (fun t => value (taylor q r i t) u (axis i)) 0 = 0

theorem Natural.direction (T : Natural) (q : Jet) (r : Idx → Jet) (i : Idx) (u : V) :
    deriv (fun t => T.value (taylor q r i t) u (axis i)) 0 =
    fderiv ℝ T.value (normal q) (0, slice q i, r i) u (axis i) := by
  have h : DifferentiableAt ℝ T.value (taylor q r i 0) := by
    rw [taylor_zero]; exact (T.smooth q).differentiableAt (by decide)
  have e := HasFDerivAt.comp_hasDerivAt (E := Tensor) (F := Data) (l := T.value)
    (l' := fderiv ℝ T.value (taylor q r i 0)) 0 h.hasFDerivAt (taylor_deriv q r i)
  rw [taylor_zero] at e
  exact (fixedArg (fixedArg e u) (axis i)).deriv

def Natural.law (T : Natural) : Law where
  value := T.value
  smooth := T.smooth
  symmetric := T.symmetric
  cubic q p C hc he := by
    ext u v
    exact T.coordinate q p LinearMap.id (fun _ _ => rfl) C hc
      (by simpa only [transform_id] using he) u v
  covariant L h t v w u := by
    apply T.coordinate _ _ L h 0 (by constructor <;> intros <;> rfl) _ u u
    intro a b c d
    simp [transform_square]
  conserved q r hr u := by
    simpa only [T.direction] using T.divergence q r hr u

/-- Four-dimensional uniqueness for a local natural operator of order
at most two. The same two real numbers work for all metric Taylor data. -/
theorem Natural.lovelock (T : Natural) :
    ∃! c : ℝ × ℝ, ∀ (q : Jet) (j l : Idx),
      sign j * sign l * T.value (normal q) (axis j) (axis l) =
        c.1 * eta j l + c.2 * einstein q j l :=
  T.law.unique_coefficients

end
end FromAxioms.Lovelock
