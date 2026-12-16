import FromAxioms.GalileanLimit

/-!
# Fixed rotations in the contraction

The standard boost is equivariant under rotations. Consequently a
rotation before the boost acts in exactly the same way at every light
speed. It changes the momentum argument and acts on the spin fiber.
-/

namespace FromAxioms.GalileanRotations

open Matrix Wigner MeasureTheory GalileanKinematics GalileanPackets GalileanLimit Filter Topology
open scoped ContDiff
noncomputable section

variable {m : ℝ}

private theorem formula (hm : 0 < m) (p : Shell m) (v : Fin 4 → ℝ) :
    boost m p.momentum *ᵥ v = Gauge.metric *ᵥ v +
      (((p.momentum + ![m,0,0,0]) ⬝ᵥ v) / (m * (p.momentum 0 + m))) •
        (p.momentum + ![m,0,0,0]) := by
  have he := (add_pos p.energy_pos hm).ne'
  funext i
  fin_cases i <;> simp [mulVec_apply4, boost, Gauge.metric,dotProduct,Fin.sum_univ_four]
    <;> field_simp <;> ring!

def axes (hm : 0 < m) (R : Rot) : timeKeeping := rotationToLittleGroup hm R

theorem axes_matrix (hm : 0 < m) (R : Rot) : toMatrix (axes hm R) = embed R.val := rfl

theorem axes_inv (hm : 0 < m) (R : Rot) : (axes hm R)⁻¹ = axes hm R⁻¹ :=
  (congrArg (fun g : MulAction.stabilizer timeKeeping (rest hm) => g.val)
    ((littleGroupEquiv hm).symm.map_inv R)).symm

theorem equivariant (hm : 0 < m) (R : Rot) (p : Shell m) :
    embed R.val * boost m p.momentum =
      boost m (axes hm R • p).momentum * embed R.val := by
  let A := embed R.val
  have hA : Aᵀ * A = 1 := by
    rw [show A = embed R.val from rfl, ← embed_transpose, ← embed_mul,
      (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.property, embed_one]
  have e : (A *ᵥ p.momentum) 0 = p.momentum 0 := by simp [A,embed,mulVec_apply4]
  have dot (v w : Fin 4 → ℝ) : (A *ᵥ v) ⬝ᵥ A *ᵥ w = v ⬝ᵥ w := by
    rw [dotProduct_mulVec, vecMul_mulVec, hA, vecMul_one]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, formula hm p, formula hm (axes hm R • p),
    smul_momentum, axes_matrix, e, mulVec_add, mulVec_smul,
    mulVec_mulVec, ← metric_mul_embed, ← mulVec_mulVec]
  rw [← embed_fixes_rest R.val m, ← mulVec_add, dot]
  simp only [mulVec_add,embed_fixes_rest]

theorem rotation (hm : 0 < m) (R : Rot) (p : Shell m) :
    wignerRotation hm (axes hm R) p = R := by
  apply Subtype.ext
  have e := embed_wignerRotation hm (axes hm R) p
  rw [← smul_momentum, axes_matrix, Matrix.mul_assoc, equivariant hm R p, ← Matrix.mul_assoc,
    (boost_isFrame hm (axes hm R • p).on_shell (axes hm R • p).energy_pos).inv_eq,
    (boost_isFrame hm (axes hm R • p).on_shell (axes hm R • p).energy_pos).inv_mul, Matrix.one_mul] at e
  simpa only [spaceBlock_embed] using congrArg spaceBlock e

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (D : Rot →* Module.End ℂ V)

def rotate (R : Rot) (f : Momentum → V) (p : Momentum) : V :=
  D R (f ((R⁻¹).val *ᵥ p))

theorem rotation_on_shell (hm : 0 < m) (R : Rot) (f : Momentum → V) :
    massiveParticle hm (D.comp (littleGroupEquiv hm).toMonoidHom) (axes hm R)
        (liftPacket m f) = liftPacket m (rotate D R f) := by
  funext k
  change D (wignerRotation hm (axes hm R) ((axes hm R)⁻¹ • k))
    (liftPacket m f ((axes hm R)⁻¹ • k)) = _
  rw [rotation, axes_inv, liftPacket, smul_momentum, axes_matrix, map_smul]
  have e (A : Matrix (Fin 3) (Fin 3) ℝ) :
      spatial (embed A *ᵥ k.momentum) = A *ᵥ spatial k.momentum := by
    funext i
    fin_cases i <;> simp [spatial,embed,mulVec,dotProduct,Fin.sum_univ_three,
      Fin.sum_univ_four]
  rw [e, show (embed (R⁻¹).val *ᵥ k.momentum) 0 = k.momentum 0 by simp [embed,mulVec_apply4]]
  rfl

theorem smooth_rotate (hD : ContinuousSpin D) (R : Rot) {f : Momentum → V}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rotate D R f) := by
  let L : V →L[ℂ] V := ⟨D R, (show Continuous fun z : Rot × V => D z.1 z.2 from hD).comp
    (continuous_const.prodMk continuous_id)⟩
  let A := (R⁻¹).val.mulVecLin.toContinuousLinearMap
  exact (L.restrictScalars ℝ).contDiff.comp (hf.comp A.contDiff)

theorem compact_rotate (R : Rot) {f : Momentum → V} (hf : HasCompactSupport f) :
    HasCompactSupport (rotate D R f) := by
  have ec : Continuous (fun p => R.val *ᵥ p) := R.val.mulVecLin.continuous_of_finiteDimensional
  apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image ec)
  intro p h
  refine ⟨(R⁻¹).val *ᵥ p, subset_tsupport f ?_, ?_⟩
  · intro e
    exact h (by simp only [rotate,e,map_zero])
  · change R.val *ᵥ ((R⁻¹).val *ᵥ p) = p
    rw [mulVec_mulVec, show R.val * (R⁻¹).val = 1 from congrArg Subtype.val (mul_inv_cancel R),
      one_mulVec]

variable (hm : 0 < m) (R : Rot) (u a : Momentum) (t : ℝ)

/-- A fixed rotation followed by a boost, a translation, and removal
of the rest phase. The representation acts at their product. -/
def motion (f : Momentum → V) (c : Set.Ioi (0 : ℝ)) (p : Momentum) : V :=
  let hc : 0 < c.val := c.property
  let H := mul_pos hm hc
  let k := shellPoint H p
  QuantumField.phase (m * c.val^2 * t) •
    QuantumField.phase (p ⬝ᵥ a - c.val * k.momentum 0 * t) •
      ((Real.sqrt (k.momentum 0) : ℂ)⁻¹ •
        massiveParticle H (D.comp (littleGroupEquiv H).toMonoidHom)
          (frame c.val⁻¹ u * axes H R) (liftPacket (m*c.val) f) k)

theorem motion_eq (f : Momentum → V) (c : Set.Ioi (0 : ℝ)) :
    motion D hm R u a t f c = stripped hm D c.property u a t (rotate D R f) := by
  funext p
  unfold motion
  dsimp only
  rw [map_mul, Module.End.mul_apply, rotation_on_shell]
  rfl

variable {f : Momentum → V} (hD : ContinuousSpin D) (hf : ContDiff ℝ ∞ f)
  (hk : HasCompactSupport f)

include hD hf hk in
theorem motion_mem (c : Set.Ioi (0 : ℝ)) : MemLp (motion D hm R u a t f c) 2 volume := by
  rw [motion_eq]
  exact stripped_mem hm D hD u a t (smooth_rotate D hD R hf).continuous (compact_rotate D R hk) c

/-- The contraction for a combined frame change on C∞ packets of
compact momentum support, in the norm of the common L² space. -/
theorem full_contraction :
    Tendsto (fun c : Set.Ioi (0 : ℝ) =>
      (motion_mem D hm R u a t hD hf hk c).toLp _) atTop
      (𝓝 ((galilean_mem hm u a t (smooth_rotate D hD R hf).continuous
        (compact_rotate D R hk)).toLp _)) := by
  apply (contraction hm D hD u a t (smooth_rotate D hD R hf) (compact_rotate D R hk)).congr'
  filter_upwards with c
  exact (stripped_mem hm D hD u a t (smooth_rotate D hD R hf).continuous
    (compact_rotate D R hk) c).toLp_congr (motion_mem D hm R u a t hD hf hk c)
      (Eventually.of_forall fun p => congrFun (motion_eq D hm R u a t f c).symm p)

end
end FromAxioms.GalileanRotations
