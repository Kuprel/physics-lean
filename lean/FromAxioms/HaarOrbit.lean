import FromAxioms.FrameChange

/-!
# From almost-everywhere statements to the whole little group

At a fixed output momentum p, left multiplication by the stabilizer
of p leaves the input momentum unchanged and runs the Wigner element
through the reference little group. Use Haar invariance on a countable
dense set of such multipliers, then continuity on the finite fiber.
-/

namespace FromAxioms.HaarOrbit
open SpinFrame SpinPoincare Wigner FrameChange MeasureTheory Filter TopologicalSpace
noncomputable section

variable {m : ℝ} {k : Shell m} (L : Section k)
variable {μ : Measure (Shell m)} [SFinite μ]

abbrev haar := (Measure.haar : Measure Spinor)
abbrev Little (k : Shell m) := MulAction.stabilizer Spinor k

def residual (p : Shell m) (A : Spinor) : Little k :=
  wignerElement k L.frame L.sends A (A⁻¹ • p)

theorem residual_value (p : Shell m) (A : Spinor) :
    (residual L p A).1 = (L.frame p)⁻¹ * A * L.frame (A⁻¹ • p) := by
  rw [residual,wignerElement_coe,smul_inv_smul]

def localTurn (p : Shell m) (h : Little k) := L.frame p * h.1 * (L.frame p)⁻¹

theorem fixed (p : Shell m) (h : Little k) : localTurn L p h • p = p := by
  have e : (L.frame p)⁻¹ • p = k := inv_smul_eq_iff.mpr (L.sends p).symm
  rw [localTurn,mul_smul,e,mul_smul,MulAction.mem_stabilizer_iff.mp h.2,L.sends]

theorem input (p : Shell m) (h : Little k) (A : Spinor) :
    (localTurn L p h * A)⁻¹ • p = A⁻¹ • p := by
  rw [_root_.mul_inv_rev,mul_smul,inv_smul_eq_iff.mpr (fixed L p h).symm]

theorem residual_mul (p : Shell m) (h : Little k) (A : Spinor) :
    residual L p (localTurn L p h * A) = h * residual L p A := by
  apply Subtype.ext
  rw [residual_value,input,Subgroup.coe_mul,residual_value]
  simp [localTurn,mul_assoc]

include L in
/-- No nonzero wavefunction can be missed by Haar-almost every frame
when looking from any prescribed point of a transitive shell. -/
theorem hit (inv : ∀ A : Spinor, MeasurePreserving (fun p => A • p) μ μ)
    {V : Type*} [NormedAddCommGroup V] (f : Lp V 2 μ) (nz : f ≠ 0)
    (p : Shell m) {P : Spinor → Prop} (hP : ∀ᵐ A ∂haar, P A) :
    ∃ A, P A ∧ f (A⁻¹ • p) ≠ 0 := by
  by_contra! h
  have miss (q : Shell m) : ∀ᵐ A ∂haar, f (A⁻¹ • q) = 0 := by
    let B := L.frame p * (L.frame q)⁻¹
    have e : B • q = p := by
      rw [show B = _ from rfl,mul_smul,inv_smul_eq_iff.mpr (L.sends q).symm,L.sends]
    filter_upwards [(measurePreserving_mul_left haar B).quasiMeasurePreserving.ae hP] with A a
    have d := h (B*A) a
    rw [_root_.mul_inv_rev,mul_smul,inv_smul_eq_iff.mpr e.symm] at d
    exact d
  have me : MeasurableSet {z : Shell m × Spinor | f (z.2⁻¹ • z.1) = 0} := by
    let _ := borel V
    have : BorelSpace V := ⟨rfl⟩
    exact ((Lp.stronglyMeasurable f).measurable.comp
      (continuous_snd.inv.smul continuous_fst).measurable) (measurableSet_singleton 0)
  have all : ∀ᵐ A ∂haar, ∀ᵐ q ∂μ, f (A⁻¹ • q) = 0 :=
    (Measure.ae_ae_comm me).mp (ae_of_all μ miss)
  obtain ⟨A,hA⟩ := all.exists
  apply nz
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero V 2 μ).symm
  filter_upwards [(inv A).quasiMeasurePreserving.ae hA] with q hq
  change f q = 0
  simpa only [inv_smul_smul] using hq

/-- The exceptional set in momentum may depend on a frame. Fubini first
removes that dependence for almost every frame. At those pairs we can
then vary the little-group element freely. -/
theorem all_fiber (Q : Shell m → Shell m → Little k → Prop)
    (closed : ∀ p q, IsClosed {h | Q p q h})
    (me : MeasurableSet {z : Spinor × Shell m |
      Q z.2 (z.1⁻¹ • z.2) (residual L z.2 z.1)})
    (base : ∀ A : Spinor, ∀ᵐ p ∂μ, Q p (A⁻¹ • p) (residual L p A)) :
    ∀ᵐ p ∂μ, ∀ᵐ A ∂haar, ∀ h, Q p (A⁻¹ • p) h := by
  have e : ∀ᵐ p ∂μ, ∀ᵐ A ∂haar, Q p (A⁻¹ • p) (residual L p A) :=
    (Measure.ae_ae_comm me).mp (ae_of_all haar base)
  filter_upwards [e] with p hp
  let : SecondCountableTopology (↥(Little k)) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let d := denseSeq (↥(Little k))
  have many : ∀ᵐ A ∂haar, ∀ i, Q p (A⁻¹ • p) (d i * residual L p A) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(measurePreserving_mul_left haar (localTurn L p (d i))).quasiMeasurePreserving.ae hp]
      with A hA
    simpa only [input,residual_mul] using hA
  filter_upwards [many] with A hA
  have c : IsClosed {b : Little k | Q p (A⁻¹ • p) (b * residual L p A)} :=
    (closed p _).preimage (continuous_id.mul continuous_const)
  have sub : Set.range d ⊆ {b | Q p (A⁻¹ • p) (b * residual L p A)} := by
    rintro _ ⟨i,rfl⟩
    exact hA i
  intro h
  have v : Q p (A⁻¹ • p) ((h * (residual L p A)⁻¹) * residual L p A) :=
    closure_minimal sub c (denseRange_denseSeq _ (h * (residual L p A)⁻¹))
  rwa [inv_mul_cancel_right] at v

end
end FromAxioms.HaarOrbit
