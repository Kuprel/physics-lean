import math.SpinIrrep

/-!
# The circle of nonzero little-group momenta

For a massless particle the upper triangular stabilizer acts by plane
motions. The two null translations act as characters on a circle of
radius r. A full turn may act by either sign. Both representations
live on square-integrable functions on the circle.
-/

namespace Theory.ContinuousSpin
open MeasureTheory Filter SpinFrame SpinLittle SpinPoincare Wigner WaveHilbert
open Matrix ComplexConjugate
noncomputable section

scoped instance : MeasurableSpace Circle := borel _
scoped instance : BorelSpace Circle := ⟨rfl⟩

abbrev σ := (Measure.haar : Measure Circle)
abbrev Fiber := Lp ℂ 2 σ

scoped instance countable_fiber : SecondCountableTopology (↥Fiber) := by
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  unfold Fiber
  infer_instance

theorem entry_norm (A : Light) : ‖entry A‖ = 1 := by
  obtain ⟨a,b,t,rfl⟩ := exists_move A
  rw [entry_move,Complex.norm_exp]
  simp

def root : Light →* Circle where
  toFun A := ⟨entry A,mem_sphere_zero_iff_norm.mpr (entry_norm A)⟩
  map_one' := Circle.ext (map_one entry)
  map_mul' A B := Circle.ext (map_mul entry A B)

def spin (A : Light) : Circle := (root A)⁻¹ ^ 2

def offset (A : Light) : ℂ := mat A.1 0 1 / entry A

theorem offset_mul (A B : Light) :
    offset (A * B) = offset A + offset B * (spin A : ℂ) := by
  have ha : entry A ≠ 0 := (entry.toHomUnits A).ne_zero
  have hb : entry B ≠ 0 := (entry.toHomUnits B).ne_zero
  have det : mat A.1 0 0 * entry A = 1 := by
    have h := det_mat A.1
    rw [det_fin_two,triangular,mul_zero,sub_zero] at h
    exact h
  have eq : mat A.1 0 0 = (entry A)⁻¹ := eq_inv_of_mul_eq_one_left det
  rw [offset,Subgroup.coe_mul,mat_mul,Matrix.mul_apply,Fin.sum_univ_two,eq,map_mul,offset,offset,
    spin,Circle.coe_pow,Circle.coe_inv]
  change ((entry A)⁻¹ * mat B.1 0 1 + mat A.1 0 1 * entry B) / _ =
    _ + _ * (entry A)⁻¹ ^ 2
  field_simp
  ring1

def phase (r : ℝ) (s : Bool) (A : Light) (z : Circle) :=
  (if s then entry A else 1) * Complex.exp ((r * (offset A * (z:ℂ)).re : ℝ) * Complex.I)

theorem phase_mul (r : ℝ) (s : Bool) (A B : Light) (z : Circle) :
    phase r s (A*B) z = phase r s A z * phase r s B (spin A * z) := by
  have e : (if s then entry (A*B) else 1) =
      (if s then entry A else 1) * (if s then entry B else 1) := by
    cases s <;> simp
  rw [phase,phase,phase,e,offset_mul,add_mul,mul_assoc (offset B),Circle.coe_mul,
    Complex.add_re,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  exact mul_mul_mul_comm _ _ _ _

def wave (r : ℝ) (s : Bool) : Light →* Module.End ℂ (Circle → ℂ) where
  toFun A :=
    { toFun f z := phase r s A z * f (spin A * z)
      map_add' := by intro f g; ext z; simp [mul_add]
      map_smul' := by intro c f; ext z; simp [mul_left_comm] }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext z
    have e : offset 1 = 0 := by simp [offset,mat_one,Matrix.one_apply]
    change phase r s 1 z * f (spin 1 * z) = f z
    simp [phase,e,spin]
  map_mul' := by
    intro A B
    apply LinearMap.ext
    intro f
    funext z
    change phase r s (A*B) z * f (spin (A*B) * z) =
      phase r s A z * (phase r s B (spin A * z) * f (spin B * (spin A * z)))
    rw [phase_mul]
    simp only [spin,map_mul,_root_.mul_inv_rev,mul_pow,mul_assoc]

theorem entry_cont : Continuous entry :=
  (SpinTopology.continuous_mat.comp continuous_subtypeVal).matrix_elem 1 1

theorem offset_cont : Continuous offset :=
  ((SpinTopology.continuous_mat.comp continuous_subtypeVal).matrix_elem 0 1).div
    entry_cont (fun A => (entry.toHomUnits A).ne_zero)

theorem spin_cont : Continuous spin := by
  have h : Continuous root := entry_cont.subtype_mk _
  exact h.inv.pow 2

theorem phase_cont (r : ℝ) (s : Bool) :
    Continuous (fun q : Light × Circle => phase r s q.1 q.2) := by
  have e : Continuous (fun A : Light => if s then entry A else (1:ℂ)) := by
    cases s
    · exact continuous_const
    · exact entry_cont
  exact (e.comp continuous_fst).mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul
    (Complex.continuous_re.comp ((offset_cont.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd))))).mul
      continuous_const))

theorem norm_phase (r : ℝ) (s : Bool) (A : Light) (z : Circle) : ‖phase r s A z‖ = 1 := by
  cases s <;> simp [phase,entry_norm,Complex.norm_exp]

def orbit (r : ℝ) (s : Bool) : Action Light σ ℂ where
  U := wave r s
  back A z := spin A * z
  preserves A := measurePreserving_mul_left _ _
  length A f z := by
    change ‖phase r s A z * f (spin A * z)‖ = _
    rw [norm_mul,norm_phase,one_mul]
  joint f hf := (phase_cont r s).measurable.mul
    (hf.comp ((spin_cont.comp continuous_fst).mul continuous_snd).measurable)

def D (r : ℝ) (s : Bool) : Light →* Module.End ℂ Fiber where
  toFun A := (orbit r s).linear A
  map_one' := LinearMap.ext ((orbit r s).one)
  map_mul' A B := LinearMap.ext ((orbit r s).mul A B)

theorem norm_D (r : ℝ) (s : Bool) (A : Light) (f : Fiber) : ‖D r s A f‖ = ‖f‖ :=
  (orbit r s).norm A f

theorem strong (r : ℝ) (s : Bool) (f : Fiber) : Continuous fun A => D r s A f := by
  let : SecondCountableTopology (↥Light) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have closed : IsClosed (Light : Set Spinor) := by
    change IsClosed {A : Spinor | A • lightRay = lightRay}
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  let : LocallyCompactSpace (↥Light) := closed.locallyCompactSpace
  exact (orbit r s).strong f

theorem joint_of_strong {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T : G →* Module.End ℂ V)
    (length : ∀ g v, ‖T g v‖ = ‖v‖) (cont : ∀ v, Continuous fun g => T g v) :
    Continuous (fun z : G × V => T z.1 z.2) := by
  have iso (A : G) : Isometry (T A) :=
    Isometry.of_dist_eq fun f g => by rw [dist_eq_norm,← map_sub,length,dist_eq_norm]
  have h := continuous_prod_of_continuous_lipschitzWith
    (fun z : V × G => T z.2 z.1) 1 cont (fun A => (iso A).lipschitzWith)
  exact h.comp continuous_swap

theorem joint (r : ℝ) (s : Bool) :
    Continuous (fun z : Light × Fiber => D r s z.1 z.2) :=
  joint_of_strong (D r s) (norm_D r s) (strong r s)

theorem D_ae (r : ℝ) (s : Bool) (A : Light) (f : Fiber) :
    ∀ᵐ z ∂σ, D r s A f z = phase r s A z * f (spin A * z) :=
  (orbit r s).apply_ae A f

def shear (u : ℂ) : Light := move (-u.re) u.im 0

theorem on_move (a b t : ℝ) : offset (move a b t) = -(a:ℂ) + b * Complex.I := by
  have e : mat (move a b t).1 0 1 = (-(a:ℂ) + b * Complex.I) * entry (move a b t) := by
    rw [entry_move]
    change mat (SpinLift.shear a b * SpinLift.rot t) 0 1 = _
    rw [mat_mul,SpinLift.mat_rot]
    simp [mat,SpinLift.shear,Qubit.U,Matrix.mul_apply,Fin.sum_univ_two]
  rw [offset,e]
  exact mul_div_cancel_right₀ _ (show entry (move a b t) ≠ 0 from (entry.toHomUnits _).ne_zero)

theorem shear_ae (r : ℝ) (s : Bool) (u : ℂ) (f : Fiber) :
    ∀ᵐ z ∂σ, D r s (shear u) f z =
      Complex.exp ((r * (u * (z:ℂ)).re : ℝ) * Complex.I) * f z := by
  have e : entry (shear u) = 1 := by simp [shear,entry_move]
  have a : spin (shear u) = 1 := by
    have he : root (shear u) = 1 := Circle.ext e
    simp [spin,he]
  have b : offset (shear u) = u := by simp [shear,on_move]
  filter_upwards [D_ae r s (shear u) f] with z h
  simp [h,phase,e,b,a]

theorem spin_onto : Function.Surjective spin := by
  intro z
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  refine ⟨move 0 0 (-t),Circle.ext ?_⟩
  rw [spin,Circle.coe_pow,Circle.coe_inv]
  change (entry _ )⁻¹ ^ 2 = _
  rw [entry_move,Circle.coe_exp,sq,← Complex.exp_neg,← Complex.exp_add]
  push_cast
  ring_nf

theorem sheet (r : ℝ) (s : Bool) (f : Fiber) :
    D r s (move 0 0 (2*Real.pi)) f = (if s then (-1:ℂ) else 1) • f := by
  let A := move 0 0 (2*Real.pi)
  have e : entry A = -1 := by simp [A,entry_move,Complex.exp_pi_mul_I]
  have a : spin A = 1 := by
    apply Circle.ext
    rw [spin,Circle.coe_pow,Circle.coe_inv]
    change (entry A)⁻¹ ^ 2 = (1:ℂ)
    rw [e]; norm_num
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ f).symm
  filter_upwards [D_ae r s A f] with z h
  have b : offset A = 0 := by simp [A,on_move]
  change D r s A f z = (if s then (-1:ℂ) else 1) * f z
  simp [h,phase,e,b,a]

section Induction
open SpinOrbit SpinWave SpinIrrep FrameChange MomentumSpectrum BorelFrames ParticleHilbert

local instance : MeasurableSpace Fiber := borel _
local instance : BorelSpace Fiber := ⟨rfl⟩

def induced (r : ℝ) (s : Bool) : Action Lifted ShellMeasure.light Fiber :=
  ParticleHilbert.action lightRay massless (D r s) _ ShellMeasure.light_invariant light_frames
    (joint r s) (norm_D r s)

abbrev Space := Lp Fiber 2 ShellMeasure.light

def model (r : ℝ) (s : Bool) : Model lightFrames ShellMeasure.light Fiber where
  inv := ShellMeasure.light_invariant
  U := (induced r s).representation
  D := D r s
  cont := joint r s
  law := by
    intro a f
    refine ((induced r s).apply_ae (translate a) f).trans ?_
    exact Eventually.of_forall fun p => translation lightRay massless (D r s) a f p
  frame := by
    intro A f
    filter_upwards [(induced r s).apply_ae ⟨0,A⟩ f] with p e
    refine e.trans ?_
    exact (congrArg (fun z : ℂ => z • D r s (HaarOrbit.residual lightFrames p A)
      (f (A⁻¹ • p))) (phase_zero p)).trans (one_smul ℂ _)

theorem continuous (r : ℝ) (s : Bool) (f : Space) :
    Continuous fun g => (model r s).U g f :=
  (induced r s).strong f
end Induction

end
end Theory.ContinuousSpin
