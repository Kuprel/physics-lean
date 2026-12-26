import math.ParticleHilbert

/-!
# Independence of measurable frames

Two choices of frame differ at each momentum by an element of the
reference stabilizer. This defines a unitary map on the Hilbert space.
Conjugating the original representation by this map gives precisely the
induction formula in the new frames, including the translation phase.
-/

namespace Theory.FrameChange
open MeasureTheory SpinFrame SpinPoincare Wigner SpinOrbit SpinWave ParticleHilbert SpinPower
noncomputable section

variable {m : ℝ} {k : Shell m}

structure Section (k : Shell m) where
  frame : Shell m → Spinor
  sends : ∀ p, frame p • k = p
  borel : Measurable frame

def relative (L M : Section k) (p : Shell m) : MulAction.stabilizer Spinor k :=
  ⟨(M.frame p)⁻¹ * L.frame p,by rw [MulAction.mem_stabilizer_iff,mul_smul,L.sends,
    inv_smul_eq_iff,M.sends]⟩

theorem relative_measurable (L M : Section k) : Measurable (relative L M) :=
  (M.borel.inv.mul L.borel).subtype_mk

theorem relation (L M : Section k) (g : Spinor) (p : Shell m) :
    relative L M p * wignerElement k L.frame L.sends g (g⁻¹ • p) =
    wignerElement k M.frame M.sends g (g⁻¹ • p) * relative L M (g⁻¹ • p) := by
  apply Subtype.ext
  simp [relative,mul_assoc]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] {μ : Measure (Shell m)}
variable (D : MulAction.stabilizer Spinor k →* Module.End ℂ V)
variable (cont : Continuous (fun z : MulAction.stabilizer Spinor k × V => D z.1 z.2))
variable (unit : ∀ h v, ‖D h v‖ = ‖v‖)

def change (L M : Section k) (f : Shell m → V) (p : Shell m) : V :=
  D (relative L M p) (f p)

include cont unit in
theorem mem (L M : Section k) (f : Lp V 2 μ) : MemLp (change D L M f) 2 μ := by
  have c : Measurable (change D L M f) :=
    cont.measurable.comp ((relative_measurable L M).prodMk (Lp.stronglyMeasurable f).measurable)
  exact (Lp.memLp f).of_le c.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (unit _ _).le)

def apply (L M : Section k) (f : Lp V 2 μ) : Lp V 2 μ :=
  (mem D cont unit L M f).toLp _

theorem apply_ae (L M : Section k) (f : Lp V 2 μ) :
    ⇑(apply D cont unit L M f) =ᵐ[μ] change D L M f :=
  (mem D cont unit L M f).coeFn_toLp

theorem inverse (L M : Section k) (f : Lp V 2 μ) :
    apply D cont unit M L (apply D cont unit L M f) = f := by
  apply Lp.ext
  refine (apply_ae _ _ _ _ _ _).trans ?_
  filter_upwards [apply_ae D cont unit L M f] with p h
  have e : relative M L p * relative L M p = 1 := Subtype.ext (by simp [relative,mul_assoc])
  change D (relative M L p) _ = _
  rw [h,change,← mul_apply_eq_comp,← map_mul,e,map_one,one_apply_eq_self]

def unitary (L M : Section k) : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ where
  toFun := apply D cont unit L M
  invFun := apply D cont unit M L
  left_inv := inverse D cont unit L M
  right_inv := inverse D cont unit M L
  map_add' f h := by
    apply Lp.ext
    refine (apply_ae _ _ _ _ _ _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [Lp.coeFn_add f h,apply_ae D cont unit L M f,apply_ae D cont unit L M h]
      with p e ef eh
    simp only [change,e,Pi.add_apply,map_add,ef,eh]
  map_smul' c f := by
    apply Lp.ext
    refine (apply_ae _ _ _ _ _ _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
    filter_upwards [Lp.coeFn_smul c f,apply_ae D cont unit L M f] with p e ef
    simp only [change,e,Pi.smul_apply,map_smul,ef]
  norm_map' f := by
    have e : eLpNorm (change D L M f) 2 μ = eLpNorm f 2 μ :=
      eLpNorm_congr_norm_ae (mem D cont unit L M f).aestronglyMeasurable
        (Lp.aestronglyMeasurable f) (Filter.Eventually.of_forall fun p => unit _ _)
    change ‖apply D cont unit L M f‖ = ‖f‖
    rw [apply,Lp.norm_toLp,e,Lp.norm_def]

def formula (M : Section k) (g : Lifted) (f : Shell m → V) (p : Shell m) : V :=
  phase g.shift p • induced k M.frame M.sends D g.linear f p

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem intertwine (L M : Section k) (g : Lifted) (f : Shell m → V) :
    change D L M (formula D L g f) = formula D M g (change D L M f) := by
  funext p
  rw [change,formula,formula,map_smul,induced_apply,induced_apply,change,
    ← mul_apply_eq_comp,← map_mul,relation,map_mul,mul_apply_eq_comp]

include cont unit in
/-- One fixed unitary intertwines all motions, with arbitrary Borel
representatives for the same momentum orbit. -/
theorem equivalent (inv : ∀ A : Spinor, MeasurePreserving (fun p => A • p) μ μ)
    (L M : Section k) (R : Lifted →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ))
    (hR : ∀ g f, ⇑(R g f) =ᵐ[μ] formula D L g f) :
    ∃ U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ,
      ∀ g f, ⇑(U (R g (U.symm f))) =ᵐ[μ] formula D M g f := by
  let U : Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ := unitary D cont unit L M
  refine ⟨U,fun g f => ?_⟩
  have a : ⇑f =ᵐ[μ] change D L M (U.symm f) := by
    have e : ⇑(U (U.symm f)) =ᵐ[μ] change D L M (U.symm f) := apply_ae D cont unit _ _ _
    rwa [U.apply_symm_apply] at e
  refine (apply_ae D cont unit L M (R g (U.symm f))).trans ?_
  apply Filter.EventuallyEq.trans (g := change D L M (formula D L g (U.symm f)))
  · filter_upwards [hR g (U.symm f)] with p hp
    exact congrArg (D (relative L M p)) hp
  rw [intertwine]
  filter_upwards [(inv g.linear⁻¹).quasiMeasurePreserving.ae_eq_comp a] with p hp
  simp only [formula,induced_apply]
  rw [show f (g.linear⁻¹ • p) = _ from hp]
  rfl

def restFrames (hm : 0 < m) : Section (rest hm) :=
  ⟨representatives _ (SpinOrbit.massive hm),carries _ _, BorelFrames.massive_frames hm⟩

def lightFrames : Section lightRay :=
  ⟨representatives _ massless,carries _ _,BorelFrames.light_frames⟩

theorem massive_equivalent (hm : 0 < m) (n : ℕ) (M : Section (rest hm)) :
    ∃ U : MassiveSpace hm n ≃ₗᵢ[ℂ] MassiveSpace hm n,
      ∀ g f, ⇑(U (ParticleHilbert.massive hm n g (U.symm f))) =ᵐ[ShellMeasure.massive hm]
        formula (spin hm n) M g f :=
  equivalent (spin hm n) (spin_cont hm n) (norm_spin hm n)
    (ShellMeasure.massive_invariant hm) (restFrames hm) M _ (massive_ae hm n)

theorem light_equivalent (n : ℤ) (M : Section lightRay) :
    ∃ U : LightSpace ≃ₗᵢ[ℂ] LightSpace,
      ∀ g f, ⇑(U (light n g (U.symm f))) =ᵐ[ShellMeasure.light] formula (helicity n) M g f :=
  equivalent (helicity n) (helicity_cont n) (norm_helicity n)
    ShellMeasure.light_invariant lightFrames M _ (light_ae n)
end
end Theory.FrameChange
