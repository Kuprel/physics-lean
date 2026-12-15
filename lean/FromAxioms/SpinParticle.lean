import FromAxioms.SpinWave
import FromAxioms.SpinWeights

/-!
# Particle wavefunctions for integer and half-integer spin

For every n ≥ 0 take the (n+1)-state irreducible spin n/2 at rest and
induce it on the full massive shell. For zero mass use the one-dimensional
characters indexed by signed integers. In both families a full spatial
turn acts on the whole wavefunction by a sign, at every momentum.
-/

namespace FromAxioms.SpinParticle
open SpinFrame SpinPoincare SpinLittle SpinPower SpinWave Wigner Matrix
noncomputable section

variable {m : ℝ} (hm : 0 < m)

def massive (n : ℕ) : Lifted →* Module.End ℂ (Shell m → space n) :=
  particle (rest hm) (SpinOrbit.massive hm) (spin hm n)

theorem at_rest (n : ℕ) (h : Massive hm) (ψ : Shell m → space n) :
    massive hm n ⟨0,h.1⟩ ψ (rest hm) = spin hm n h (ψ (rest hm)) :=
  reference _ _ _ _ _

theorem spin_projection (n : ℕ) (t : ℝ) (ψ : Shell m → space n) (x : Bits n) :
    (massive hm n ⟨0,SpinLift.rot t⟩ ψ (rest hm)).1 x =
      SpinWeights.phase (weight x) t * (ψ (rest hm)).1 x := by
  rw [show SpinLift.rot t = (SpinWeights.turn hm t).1 from rfl,at_rest,SpinWeights.rotate]

/-- The spin labels recovered at rest form exactly one irreducible multiplet. -/
theorem rest_multiplet (n : ℕ) :
    Module.finrank ℂ (space n) = n+1 ∧
    ∀ S : Submodule ℂ (space n),
      (∀ h : Massive hm, ∀ v ∈ S, massive hm n ⟨0,h.1⟩ (fun _ => v) (rest hm) ∈ S) →
      S = ⊥ ∨ S = ⊤ := by
  refine ⟨states n,fun S h => SpinWeights.irreducible hm S ?_⟩
  intro g v hv
  simpa only [at_rest] using h g v hv

theorem probability (n : ℕ) (g : Lifted) (ψ : Shell m → space n) :
    (∫ v, (energyOf m v)⁻¹ * ‖massive hm n g ψ (shellPoint hm v)‖ ^ 2) =
      ∫ v, (energyOf m v)⁻¹ * ‖ψ (shellPoint hm v)‖ ^ 2 :=
  total_probability hm _ (norm_spin hm n) g ψ

theorem finite_probability (n : ℕ) (g : Lifted) (ψ : Shell m → space n) :
    MeasureTheory.Integrable (fun v => (energyOf m v)⁻¹ * ‖massive hm n g ψ (shellPoint hm v)‖ ^ 2)
    ↔ MeasureTheory.Integrable (fun v => (energyOf m v)⁻¹ * ‖ψ (shellPoint hm v)‖ ^ 2) :=
  integrable_iff hm _ (norm_spin hm n) g ψ

def fullTurn : Lifted := ⟨0,SpinLift.rot (2*Real.pi)⟩

theorem invisible : projection fullTurn = 1 :=
  Motion.ext rfl (by
    change project (SpinLift.rot _) = 1
    rw [SpinLift.rot_two_pi,project_neg,map_one])

theorem twice : fullTurn * fullTurn = 1 := by
  apply Motion.ext
  · change (0:Four) + spinFrames _ *ᵥ 0 = 0
    rw [Matrix.mulVec_zero,add_zero]
  · change SpinLift.rot _ * SpinLift.rot _ = 1
    rw [SpinLift.rot_two_pi,neg_mul_neg,one_mul]

theorem central (k : Shell m) :
    (-1:Spinor) ∈ MulAction.stabilizer Spinor k := by
  apply MulAction.mem_stabilizer_iff.mpr
  change project (-1) • k = k
  rw [project_neg,map_one,one_smul]

/-- A central turn has the same Wigner element at every momentum. -/
theorem turn_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    (k : Shell m) (moves : ∀ p, ∃ A : Spinor, A • k = p)
    (D : MulAction.stabilizer Spinor k →* Module.End ℂ V) (ψ : Shell m → V) (p : Shell m) :
    particle k moves D fullTurn ψ p = D ⟨-1,central k⟩ (ψ p) := by
  have e : (-1:Spinor) • p = p := MulAction.mem_stabilizer_iff.mp (central p)
  let L := SpinOrbit.representatives k moves
  have w : wignerElement k L (SpinOrbit.carries k moves) (-1) p = ⟨-1,central k⟩ := by
    apply Subtype.ext
    rw [wignerElement_coe,e,mul_neg_one,neg_mul,inv_mul_cancel]
  change phase 0 p • induced k L (SpinOrbit.carries k moves) D (SpinLift.rot _) ψ p = _
  rw [phase_zero,one_smul,SpinLift.rot_two_pi]
  have a := induced_apply_smul k L (SpinOrbit.carries k moves) D (-1) ψ p
  rw [e,w] at a
  exact a

theorem massive_sign (n : ℕ) (ψ : Shell m → space n) :
    massive hm n fullTurn ψ = ((-1:ℂ)^n) • ψ := by
  funext p
  rw [massive,turn_action]
  have e : (⟨-1,central (rest hm)⟩ : Massive hm) = SpinWeights.turn hm (2*Real.pi) :=
    Subtype.ext SpinLift.rot_two_pi.symm
  rw [e,SpinWeights.sign]
  rfl

theorem root_sign :
    HelicityCover.root (identify ⟨-1,central lightRay⟩) = -1 := by
  apply Units.ext
  change mat (-1) 1 1 = -1
  rw [mat_neg,mat_one]
  rfl

theorem massless_sign (n : ℤ) (ψ : Shell 0 → ℂ) :
    lightParticle n fullTurn ψ = ((-1:ℂ)^(-n)) • ψ := by
  funext p
  rw [lightParticle,turn_action,helicity_apply,HelicityCover.spin,
    MonoidHom.comp_apply,zpowGroupHom_apply,root_sign,Units.val_zpow_eq_zpow_val]
  rfl

/-- The fixed-ray classification applies to the stabilizer inside SL(2,ℂ). -/
theorem light_classification {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (D : Light →* Module.End ℂ V)
    (unit : ∀ g v, ‖D g v‖ = ‖v‖)
    (cont : ∀ v, ContinuousAt (fun t => D (SpinLittle.move 0 0 t) v) 0)
    (irr : ∀ S : Submodule ℂ V, (∀ g, ∀ x ∈ S, D g x ∈ S) → S = ⊥ ∨ S = ⊤) :
    Module.finrank ℂ V = 1 ∧ ∃ n : ℤ, ∀ g v, D g v = helicity n g 1 • v := by
  let U := D.comp lightEquiv.symm.toMonoidHom
  have turn (t : ℝ) : lightEquiv.symm (HelicityCover.turn t) = SpinLittle.move 0 0 t := by
    apply lightEquiv.symm_apply_eq.mpr
    change _ = identify _
    have z : HelicityCover.translation 0 0 = 1 := HelicityCover.ext Helicity.move_zero rfl
    rw [identify_move,z,one_mul]
  have c (v : V) : ContinuousAt (fun t => U (HelicityCover.turn t) v) 0 := by
    change ContinuousAt (fun t => D (lightEquiv.symm (HelicityCover.turn t)) v) 0
    simp_rw [turn]
    exact cont v
  obtain ⟨dim,n,e⟩ := HelicityCover.classification U (fun g => unit _) c (by
    intro S h
    apply irr S
    intro g x hx
    have a : D (lightEquiv.symm (lightEquiv g)) x ∈ S := h (lightEquiv g) x hx
    rwa [MulEquiv.symm_apply_apply] at a)
  refine ⟨dim,n,fun g v => ?_⟩
  have a := e (lightEquiv g) v
  change D (lightEquiv.symm (lightEquiv g)) v = _ at a
  rw [MulEquiv.symm_apply_apply] at a
  rw [helicity_apply,mul_one]
  exact a

end
end FromAxioms.SpinParticle
