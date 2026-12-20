import math.JacobiEvolution

/-!
# The covariance of an initially isotropic packet

Write the Jacobi flow as a block matrix M with initial value I. In the
normalization used below the joint covariance is M Mᵀ. Its upper left
block stays positive definite even if a position block of M is singular.
The value and first two derivatives of that one block recover the force.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Raychaudhuri Holography
open scoped Matrix.Norms.Operator

/-- A tidal history in a fixed frame with the affine parameter fixed. -/
structure Tidal (m : ℕ) where
  K : ℝ → Screen m
  cont : Continuous K
  symm : ∀ t, (K t).IsSymm

namespace Tidal
variable {m : ℕ} (F : Tidal m) (s t : ℝ)

def width : Screen m :=
  J F.K s (1,0) t * (J F.K s (1,0) t)ᵀ + J F.K s (0,1) t * (J F.K s (0,1) t)ᵀ

def cross : Screen m :=
  V F.K s (1,0) t * (J F.K s (1,0) t)ᵀ + V F.K s (0,1) t * (J F.K s (0,1) t)ᵀ

def spread : Screen m :=
  V F.K s (1,0) t * (V F.K s (1,0) t)ᵀ + V F.K s (0,1) t * (V F.K s (0,1) t)ᵀ

theorem width_symm : (F.width s t).IsSymm := by
  simp [IsSymm, width]

theorem spread_symm : (F.spread s t).IsSymm := by
  simp [IsSymm, spread]

private theorem gram_blocks (A B C D : Screen m)
    (ac : Aᵀ * C - Cᵀ * A = 0) (bd : Bᵀ * D - Dᵀ * B = 0)
    (ad : Aᵀ * D - Cᵀ * B = 1) (da : Dᵀ * A - Bᵀ * C = 1) :
    let Q := A * Aᵀ + B * Bᵀ
    let R := C * Aᵀ + D * Bᵀ
    let P := C * Cᵀ + D * Dᵀ
    Q.PosDef ∧ Q * R = Rᵀ * Q ∧ Q * P - Rᵀ * Rᵀ = 1 := by
  let M := fromBlocks A B C D
  let N := fromBlocks Dᵀ (-Bᵀ) (-Cᵀ) Aᵀ
  have nm : N * M = 1 := by
    rw [show (1 : Matrix (Fin m ⊕ Fin m) _ ℝ) = fromBlocks (1 : Screen m) 0 0
      (1 : Screen m) from fromBlocks_one.symm]
    unfold M N
    rw [fromBlocks_multiply, fromBlocks_inj]
    simp only [neg_mul]
    refine ⟨by simpa [sub_eq_add_neg] using da, ?_, ?_, ?_⟩
    · rw [sub_eq_zero.mp bd,add_neg_cancel]
    · rw [sub_eq_zero.mp ac,neg_add_cancel]
    · simpa [sub_eq_add_neg,add_comm] using ad
  have mn := mul_eq_one_comm.mp nm
  have pos := PosDef.conjTranspose_mul_self Mᵀ (mulVec_injective_of_isUnit
    ((isUnit_transpose M).mpr (IsUnit.of_mul_eq_one N mn)))
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at pos
  have inv : (M * Mᵀ) * (Nᵀ * N) = 1 := by
    rw [← mul_assoc, mul_assoc M, ← transpose_mul, nm, transpose_one, mul_one, mn]
  dsimp only
  constructor
  · unfold M at pos
    rw [fromBlocks_transpose, fromBlocks_multiply] at pos
    exact pos.submatrix (e := Sum.inl) Sum.inl_injective
  · unfold M N at inv
    rw [show (1 : Matrix (Fin m ⊕ Fin m) _ ℝ) = fromBlocks (1 : Screen m) 0 0
      (1 : Screen m) from fromBlocks_one.symm] at inv
    simp only [fromBlocks_transpose, transpose_neg, transpose_transpose,
      fromBlocks_multiply, neg_mul, mul_neg, neg_neg, fromBlocks_inj] at inv
    simp only [transpose_add, transpose_mul, transpose_transpose]
    constructor
    · have h := inv.2.1
      rw [← neg_add, mul_neg, neg_add_eq_zero] at h
      rwa [add_comm (D * Bᵀ), add_comm (B * Bᵀ)] at h
    · simpa only [← neg_add, mul_neg, sub_eq_add_neg, add_comm (D * Dᵀ),
        add_comm (B * Dᵀ)] using inv.1

variable [NeZero m]

theorem blocks :
    (F.width s t).PosDef ∧
    F.width s t * F.cross s t = (F.cross s t)ᵀ * F.width s t ∧
    F.width s t * F.spread s t - (F.cross s t)ᵀ * (F.cross s t)ᵀ = 1 := by
  have w (x y : Data m) := wronskian F.symm (deviation F.cont s x)
    (deviation F.cont s y) s t
  apply gram_blocks
  · simpa [J,V,initial F.cont] using w (1,0) (1,0)
  · simpa [J,V,initial F.cont] using w (0,1) (0,1)
  · simpa [J,V,initial F.cont] using w (1,0) (0,1)
  · simpa [J,V,initial F.cont] using congrArg Neg.neg (w (0,1) (1,0))

theorem start : F.width s s = 1 ∧ F.cross s s = 0 ∧ F.spread s s = 1 := by
  simp [width, cross, spread, J, V, initial F.cont]

theorem width_rate : HasDerivAt (F.width s) (F.cross s t + (F.cross s t)ᵀ) t := by
  have a := (deviation F.cont s (1,0) t).velocity
  have b := (deviation F.cont s (0,1) t).velocity
  apply ((Raychaudhuri.hasDerivAt_mul a (hasDerivAt_transpose a)).fun_add
    (Raychaudhuri.hasDerivAt_mul b (hasDerivAt_transpose b))).congr_deriv
  simp only [cross, transpose_add, transpose_mul, transpose_transpose]
  abel

theorem cross_rate :
    HasDerivAt (F.cross s) (F.spread s t - F.K t * F.width s t) t := by
  have a := deviation F.cont s (1,0) t
  have b := deviation F.cont s (0,1) t
  apply ((Raychaudhuri.hasDerivAt_mul a.law (hasDerivAt_transpose a.velocity)).fun_add
    (Raychaudhuri.hasDerivAt_mul b.law (hasDerivAt_transpose b.velocity))).congr_deriv
  unfold spread width
  noncomm_ring

theorem spread_rate : HasDerivAt (F.spread s)
    (-(F.K t * (F.cross s t)ᵀ) - F.cross s t * F.K t) t := by
  have a := (deviation F.cont s (1,0) t).law
  have b := (deviation F.cont s (0,1) t).law
  apply ((Raychaudhuri.hasDerivAt_mul a (hasDerivAt_transpose a)).fun_add
    (Raychaudhuri.hasDerivAt_mul b (hasDerivAt_transpose b))).congr_deriv
  simp only [cross, transpose_add, transpose_neg, transpose_mul, transpose_transpose,
    (F.symm t).eq]
  noncomm_ring

theorem width_acceleration : HasDerivAt (deriv (F.width s))
    (F.spread s t + F.spread s t - (F.K t * F.width s t + F.width s t * F.K t)) t := by
  rw [show deriv (F.width s) = _ from funext fun u => (F.width_rate s u).deriv]
  have d := F.cross_rate s t
  apply (d.fun_add (hasDerivAt_transpose d)).congr_deriv
  rw [transpose_sub, transpose_mul, (F.width_symm s t).eq, (F.symm t).eq, (F.spread_symm s t).eq]
  abel

omit [NeZero m] in
/-- The Sylvester equation with the same positive coefficient on each side
has at most one solution, including for nonsymmetric unknowns. -/
theorem sylvester {Q X Y : Screen m} (pos : Q.PosDef)
    (eq : Q * X + X * Q = Q * Y + Y * Q) : X = Y := by
  let Z := X - Y
  have zero : Q * Z + Z * Q = 0 := by
    unfold Z
    rw [mul_sub, sub_mul]
    rw [sub_add_sub_comm, eq, sub_self]
  have left := pos.posSemidef.conjTranspose_mul_mul_same Z
  have right := pos.posSemidef.mul_mul_conjTranspose_same Z
  have tr := congrArg (fun W : Screen m => (Zᴴ * W).trace) zero
  simp only [mul_add, mul_zero, trace_zero, trace_add, ← mul_assoc] at tr
  rw [trace_mul_cycle _ Z Q, trace_mul_cycle Q] at tr
  have cut := left.trace_eq_zero_iff.mp
    (show (Zᴴ * Q * Z).trace = 0 by linarith [left.trace_nonneg, right.trace_nonneg])
  rw [mul_assoc] at cut
  apply sub_eq_zero.mp
  change Z = 0
  ext i j
  have col : (fun k => Z k j) = 0 := by
    by_contra ne
    have p := pos.dotProduct_mulVec_pos ne
    have z : star (fun k => Z k j) ⬝ᵥ Q *ᵥ (fun k => Z k j) = 0 := by
      simpa only [Matrix.mul_apply, Matrix.zero_apply, conjTranspose_apply,
        dotProduct, Pi.star_apply, Matrix.mulVec_apply, Matrix.row] using congrFun (congrFun cut j) j
    exact p.ne' z
  exact congrFun col i

/-- A reconstruction by two Sylvester equations and one linear solve.
No inverse of a classical separation matrix occurs. -/
theorem recover {R P L : Screen m}
    (rate : deriv (F.width s) t = R + Rᵀ)
    (twist : F.width s t * R = Rᵀ * F.width s t)
    (pure : F.width s t * P - Rᵀ * Rᵀ = 1)
    (accel : deriv (deriv (F.width s)) t =
      P + P - (L * F.width s t + F.width s t * L)) :
    R = F.cross s t ∧ P = F.spread s t ∧ L = F.K t := by
  obtain ⟨pos,tw,ps⟩ := F.blocks s t
  have rate' := (F.width_rate s t).deriv.symm.trans rate
  have eq : R = F.cross s t := by
    apply sylvester pos
    rw [twist,tw,← add_mul,← add_mul,add_comm Rᵀ,← rate',add_comm]
  subst R
  have ep : P = F.spread s t :=
    pos.isUnit.mul_right_inj.mp (sub_left_inj.mp (pure.trans ps.symm))
  subst P
  refine ⟨rfl,rfl,sylvester pos ?_⟩
  have accel' := (F.width_acceleration s t).deriv.symm.trans accel
  rw [add_comm, add_comm (F.width s t * F.K t)]
  exact (sub_right_inj.mp accel').symm

theorem force_of_jet (G : Tidal m)
    (q : F.width s t = G.width s t)
    (v : deriv (F.width s) t = deriv (G.width s) t)
    (a : deriv (deriv (F.width s)) t = deriv (deriv (G.width s)) t) :
    F.K t = G.K t := by
  apply Eq.symm
  refine (F.recover s t (R := G.cross s t) (P := G.spread s t) (L := G.K t)
    (v.trans (G.width_rate s t).deriv) ?_ ?_ ?_).2.2
  · rw [q]; exact (G.blocks s t).2.1
  · rw [q]; exact (G.blocks s t).2.2
  · rw [q]; exact a.trans (G.width_acceleration s t).deriv

end Tidal
end
end Theory.JacobiEvolution
