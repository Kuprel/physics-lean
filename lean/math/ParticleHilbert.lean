import math.ShellMeasure
import math.SpinParticle
import math.WaveHilbert

/-!
# Strongly continuous one-particle representations

The spin and helicity formulas act on the actual Hilbert spaces of
equivalence classes with measure d³p/E. The only regularity required of
the two frame charts is Borel measurability. This proves existence for
all the indicated labels.
-/

namespace Theory.ParticleHilbert
open MeasureTheory Wigner SpinFrame SpinPoincare BorelFrames SpinOrbit SpinLittle
open SpinWave SpinPower WaveHilbert Matrix
noncomputable section

variable {m : ℝ}

theorem back_cont :
    Continuous (fun z : Lifted × Shell m => z.1.linear⁻¹ • z.2) :=
  ((BorelFrames.linear.comp continuous_fst).inv.smul continuous_snd)

theorem phase_cont :
    Continuous (fun z : Lifted × Shell m => phase z.1.shift z.2) := by
  unfold phase
  have a : Continuous (fun z : Lifted × Shell m => z.1.shift) :=
    BorelFrames.shift.comp continuous_fst
  have b : Continuous (fun z : Lifted × Shell m => z.2.momentum) :=
    continuous_momentum.comp continuous_snd
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (b.dotProduct ((continuous_const (y := Gauge.metric)).matrix_mulVec a))).mul continuous_const)

section Induced
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V]
variable (k : Shell m) (moves : ∀ p, ∃ A : Spinor, A • k = p)
variable (D : MulAction.stabilizer Spinor k →* Module.End ℂ V)

theorem wigner_measurable (hL : Measurable (representatives k moves)) :
    Measurable (fun z : Lifted × Shell m =>
      wignerElement k (representatives k moves) (carries k moves) z.1.linear
        (z.1.linear⁻¹ • z.2)) := by
  apply (measurable_comap_iff (g := Subtype.val)).mpr
  simp only [Function.comp_def,wignerElement_coe,smul_inv_smul]
  exact (((hL.comp measurable_snd).inv.mul (BorelFrames.linear.measurable.comp measurable_fst)).mul
    (hL.comp back_cont.measurable))

theorem joint (hL : Measurable (representatives k moves))
    (hD : Continuous (fun z : MulAction.stabilizer Spinor k × V => D z.1 z.2))
    (f : Shell m → V) (hf : Measurable f) :
    Measurable (fun z : Lifted × Shell m => particle k moves D z.1 f z.2) := by
  have e := hD.measurable.comp
    ((wigner_measurable k moves hL).prodMk (hf.comp back_cont.measurable))
  have r := phase_cont.measurable.smul e
  exact r

def action (μ : Measure (Shell m))
    (inv : ∀ A : Spinor, MeasurePreserving (fun p => A • p) μ μ)
    (hL : Measurable (representatives k moves))
    (hD : Continuous (fun z : MulAction.stabilizer Spinor k × V => D z.1 z.2))
    (unit : ∀ h v, ‖D h v‖ = ‖v‖) : Action Lifted μ V where
  U := particle k moves D
  back g p := g.linear⁻¹ • p
  preserves g := inv g.linear⁻¹
  length := length k moves D unit
  joint := joint k moves D hL hD

end Induced

theorem spin_cont (hm : 0 < m) (n : ℕ) :
    Continuous (fun z : Massive hm × space n => spin hm n z.1 z.2) := by
  apply continuous_induced_rng.mpr
  have c : Continuous (fun z : Massive hm × space n => mat z.1.1) :=
    SpinTopology.continuous_mat.comp (continuous_subtypeVal.comp continuous_fst)
  have v (y : Bits n) : Continuous (fun z : Massive hm × space n => z.2.1 y) :=
    (PiLp.continuous_apply 2 _ y).comp (continuous_subtypeVal.comp continuous_snd)
  apply (PiLp.continuous_toLp 2 (fun _ : Bits n => ℂ)).comp
  apply continuous_pi
  intro x
  change Continuous (fun z : Massive hm × space n =>
    ∑ y : Bits n, (∏ i, mat z.1.1 (x i) (y i)) * z.2.1 y)
  exact continuous_finsetSum _ fun y _ =>
    (continuous_finsetProd _ fun i _ => c.matrix_elem (x i) (y i)).mul (v y)

theorem helicity_cont (n : ℤ) :
    Continuous (fun z : Light × ℂ => helicity n z.1 z.2) := by
  have c : Continuous (fun z : Light × ℂ => mat z.1.1 1 1) :=
    (SpinTopology.continuous_mat.comp (continuous_subtypeVal.comp continuous_fst)).matrix_elem 1 1
  simp only [helicity_apply,HelicityCover.spin,MonoidHom.comp_apply,
    zpowGroupHom_apply,Units.val_zpow_eq_zpow_val]
  exact (c.zpow₀ (-n) (fun z => Or.inl (entry.toHomUnits z.1).ne_zero)).mul continuous_snd

def massiveAction (hm : 0 < m) (n : ℕ) :
    Action Lifted (ShellMeasure.massive hm) (space n) :=
  action (rest hm) (SpinOrbit.massive hm) (spin hm n) _
    (ShellMeasure.massive_invariant hm) (massive_frames hm) (spin_cont hm n) (norm_spin hm n)

def lightAction (n : ℤ) : Action Lifted ShellMeasure.light ℂ :=
  action lightRay massless (helicity n) _ ShellMeasure.light_invariant light_frames
    (helicity_cont n) (norm_helicity n)

abbrev MassiveSpace (hm : 0 < m) (n : ℕ) := Lp (space n) 2 (ShellMeasure.massive hm)
abbrev LightSpace := Lp ℂ 2 ShellMeasure.light

def massive (hm : 0 < m) (n : ℕ) :
    Lifted →* (MassiveSpace hm n ≃ₗᵢ[ℂ] MassiveSpace hm n) :=
  (massiveAction hm n).representation

def light (n : ℤ) : Lifted →* (LightSpace ≃ₗᵢ[ℂ] LightSpace) := (lightAction n).representation

theorem massive_ae (hm : 0 < m) (n : ℕ) (g : Lifted) (f : MassiveSpace hm n) :
    ⇑(massive hm n g f) =ᵐ[ShellMeasure.massive hm] SpinParticle.massive hm n g f :=
  (massiveAction hm n).apply_ae g f

theorem light_ae (n : ℤ) (g : Lifted) (f : LightSpace) :
    ⇑(light n g f) =ᵐ[ShellMeasure.light] lightParticle n g f :=
  (lightAction n).apply_ae g f

theorem massive_strong (hm : 0 < m) (n : ℕ) (f : MassiveSpace hm n) :
    Continuous (fun g => massive hm n g f) :=
  (massiveAction hm n).strong f

theorem light_strong (n : ℤ) (f : LightSpace) :
    Continuous (fun g => light n g f) :=
  (lightAction n).strong f

theorem massive_turn (hm : 0 < m) (n : ℕ) (f : MassiveSpace hm n) :
    massive hm n SpinParticle.fullTurn f = ((-1:ℂ)^n) • f := by
  apply Lp.ext
  refine (massive_ae _ _ _ _).trans ?_
  rw [SpinParticle.massive_sign]
  exact (Lp.coeFn_smul _ f).symm

theorem light_turn (n : ℤ) (f : LightSpace) :
    light n SpinParticle.fullTurn f = ((-1:ℂ)^(-n)) • f := by
  apply Lp.ext
  refine (light_ae _ _ _).trans ?_
  rw [SpinParticle.massless_sign]
  exact (Lp.coeFn_smul _ f).symm

end
end Theory.ParticleHilbert
