import math.JacobiCovariance

/-!
# Exact tidal fields with prescribed quadratic width

If A and I − A are positive definite, put Q(t) = I + (t − s)² A.
The smooth positive tidal matrix Q⁻¹ (I − A) Q⁻¹ gives exactly this
width for the isotropic initial data. This family exposes directions
that a collection of measurements misses, even over the entire real line.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Raychaudhuri
open scoped Matrix.Norms.Operator ContDiff

variable {m : ℕ}

namespace Tidal

private abbrev Triple (m : ℕ) := Screen m × Screen m × Screen m

private def drift (K : Screen m) : Triple m →L[ℝ] Triple m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.2.1 + (z.2.1)ᵀ, z.2.2 - K * z.1,
      -(K * (z.2.1)ᵀ) - z.2.1 * K)
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, transpose_add, mul_add, add_mul, Prod.mk_add_mk]
      exact Prod.ext (by dsimp; abel) (Prod.ext (by dsimp; abel) (by dsimp; abel))
    map_smul' := by
      intro r x
      simp [smul_add, smul_sub] }

/-- Uniqueness for the joint second moments follows from the linear flow. -/
theorem width_unique [NeZero m] (F : Tidal m) (s : ℝ)
    (Q R P : ℝ → Screen m) (q : Q s = 1) (r : R s = 0) (p : P s = 1)
    (dq : ∀ t, HasDerivAt Q (R t + (R t)ᵀ) t)
    (dr : ∀ t, HasDerivAt R (P t - F.K t * Q t) t)
    (dp : ∀ t, HasDerivAt P (-(F.K t * (R t)ᵀ) - R t * F.K t) t) :
    F.width s = Q := by
  let L := fun t => drift (F.K t)
  have h : Continuous L := by
    apply continuous_clm_apply.mpr
    intro z
    exact continuous_const.prodMk ((continuous_const.sub (F.cont.mul continuous_const)).prodMk
      ((F.cont.mul continuous_const).neg.sub (continuous_const.mul F.cont)))
  have e := Dyson.trajectory_unique h (a := s)
    (x := fun t => (F.width s t, F.cross s t, F.spread s t))
    (y := fun t => (Q t, R t, P t))
    (fun t => (F.width_rate s t).prodMk ((F.cross_rate s t).prodMk (F.spread_rate s t)))
    (fun t => (dq t).prodMk ((dr t).prodMk (dp t)))
    (by rw [q,r,p,(F.start s).1,(F.start s).2.1,(F.start s).2.2])
  exact funext fun t => congrArg Prod.fst (congrFun e t)

end Tidal

namespace QuadraticWidth

variable (A : Screen m) (s t : ℝ)

def Q : Screen m := 1 + (t - s)^2 • A
def B : Screen m := (Q A s t)⁻¹
def K : Screen m := B A s t * (1 - A) * B A s t

theorem initial : K A s s = 1 - A := by simp [K,B,Q]

variable {A} (ha : A.PosDef) (hb : (1 - A).PosDef)

include ha in
theorem positive : (Q A s t).PosDef :=
  PosDef.one.add_posSemidef (ha.posSemidef.smul (sq_nonneg _))

include ha in
theorem inverse : B A s t * Q A s t = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (positive s t ha).isUnit)

include ha hb in
theorem force_pos : (K A s t).PosDef := by
  have b : (B A s t).PosDef := posDef_inv_iff.mpr (positive s t ha)
  have h := hb.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit b.isUnit)
  rwa [b.isHermitian.eq] at h

include ha in
theorem smooth : ContDiff ℝ ∞ (K A s) := by
  have q : ContDiff ℝ ∞ (Q A s) := by unfold Q; fun_prop
  have b : ContDiff ℝ ∞ (B A s) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    obtain ⟨a,he⟩ := (positive s u ha).isUnit
    have h : ContDiffAt ℝ ∞ Ring.inverse (Q A s u) := he ▸ contDiffAt_ringInverse ℝ a
    rw [show B A s = Ring.inverse ∘ Q A s from
      funext fun v => nonsing_inv_eq_ringInverse (Q A s v)]
    exact h.comp u q.contDiffAt
  exact (b.mul contDiff_const).mul b

def field (s : ℝ) (ha : A.PosDef) (hb : (1 - A).PosDef) : Tidal m where
  K := K A s
  cont := (smooth s ha).continuous
  symm t := by
    simpa only [IsSymm, conjTranspose_eq_transpose_of_trivial] using (force_pos s t ha hb).isHermitian.eq

include ha in
private theorem commute : A * B A s t = B A s t * A := by
  apply (positive s t ha).isUnit.mul_left_inj.mp
  have e : A * Q A s t = Q A s t * A := by simp [Q, mul_add, add_mul]
  rw [mul_assoc, inverse s t ha, mul_one, mul_assoc, e, ← mul_assoc, inverse s t ha, one_mul]

private theorem q_rate (A : Screen m) (s t : ℝ) :
    HasDerivAt (Q A s) ((2 * (t-s)) • A) t := by
  apply (((((hasDerivAt_id' t).sub_const s).pow 2).smul_const A).const_add
    (1 : Screen m)).congr_deriv
  simp

include ha in
private theorem p_rate :
    HasDerivAt (fun u => A + B A s u * (1 - A))
      (-(K A s t * ((t-s) • A)ᵀ) - ((t-s) • A) * K A s t) t := by
  have d := Raychaudhuri.hasDerivAt_inv (q_rate A s t)
    (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (positive s t ha).isUnit))
  apply ((d.mul_const (1 - A)).const_add A).congr_deriv
  have sy : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.isHermitian.eq
  have cm := commute s t ha
  have c : Commute A (B A s t) := cm
  have k : K A s t * A = A * K A s t :=
    ((c.mul_right ((Commute.one_right A).sub_right (Commute.refl A))).mul_right c).symm.eq
  change - (B A s t * _ * B A s t) * _ = _
  rw [transpose_smul, sy, mul_smul_comm, smul_mul_assoc, neg_mul, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, k]
  have u : B A s t * A * B A s t * (1 - A) = A * K A s t := by
    unfold K
    have h : B A s t * (1 - A) = (1 - A) * B A s t := by
      rw [mul_sub,sub_mul,mul_one,one_mul,cm]
    rw [← cm, mul_assoc A, mul_assoc A, mul_assoc (B A s t), h, ← mul_assoc (B A s t), h]
  rw [u, mul_comm (2:ℝ), mul_smul, two_smul, smul_add, neg_add, sub_eq_add_neg (-_)]

theorem realized [NeZero m] (s : ℝ) (ha : A.PosDef) (hb : (1 - A).PosDef) :
    (field s ha hb).width s = Q A s := by
  refine (field s ha hb).width_unique s (Q A s) (fun t => (t-s) • A)
    (fun t => A + B A s t * (1 - A)) (by simp [Q]) (by simp) (by simp [B,Q]) ?_ ?_ ?_
  · intro u
    have sy : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.isHermitian.eq
    rw [transpose_smul, sy, ← two_smul ℝ, ← mul_smul]
    exact q_rate A s u
  · intro u
    change HasDerivAt _ (A + _ - K A s u * Q A s u) u
    rw [K,mul_assoc, inverse s u ha, mul_one, add_sub_cancel_right]
    apply (((hasDerivAt_id' u).sub_const s).smul_const A).congr_deriv
    simp
  · exact fun u => p_rate s u ha

end QuadraticWidth
end
end Theory.JacobiEvolution
