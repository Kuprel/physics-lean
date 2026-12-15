import FromAxioms.SpinPoincare
import FromAxioms.SpinLittle

/-!
# Induced particles on the Poincaré double cover

Translations multiply a wavefunction by exp(i p·a) in the (−,+,+,+)
convention. Lorentz invariance of the pairing gives the semidirect
product law. These are algebraic representations on functions. We also
prove length transport and, for positive mass, preservation of the
integral of the squared norm. No measurability of a chosen section,
Hilbert space completion, or exhaustion theorem is assumed here.
-/

namespace FromAxioms.SpinWave
open SpinFrame SpinPoincare SpinOrbit Wigner Matrix MeasureTheory
open Complex (I)
noncomputable section

variable {m : ℝ}

def phase (a : Four) (p : Shell m) : ℂ :=
  Complex.exp ((↑(p.momentum ⬝ᵥ (Gauge.metric *ᵥ a)) : ℂ) * I)

theorem phase_zero (p : Shell m) : phase 0 p = 1 := by simp [phase]

theorem norm_phase (a : Four) (p : Shell m) : ‖phase a p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem pairing (A : Spinor) (p : Shell m) (b : Four) :
    (A • p).momentum ⬝ᵥ (Gauge.metric *ᵥ (matrix A *ᵥ b)) =
    p.momentum ⬝ᵥ (Gauge.metric *ᵥ b) := by
  rw [momentum,← vecMul_transpose,← dotProduct_mulVec, mulVec_mulVec,mulVec_mulVec,
      (SpinFrame.frame A).eq]

theorem phase_law (a b : Four) (A : Spinor) (p : Shell m) :
    phase (a + matrix A *ᵥ b) p = phase a p * phase b (A⁻¹ • p) := by
  have h := pairing A (A⁻¹ • p) b
  rw [smul_inv_smul] at h
  simp only [phase,Matrix.mulVec_add,dotProduct_add,h,Complex.ofReal_add,add_mul,Complex.exp_add]

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (k : Shell m) (move : ∀ p, ∃ A : Spinor, A • k = p)
variable (D : MulAction.stabilizer Spinor k →* Module.End ℂ V)

def wave (g : Lifted) : Module.End ℂ (Shell m → V) where
  toFun ψ p := phase g.shift p • induced k (representatives k move) (carries k move) D g.linear ψ p
  map_add' ψ φ := by ext p; simp [smul_add]
  map_smul' c ψ := by ext p; simp [smul_comm c]

theorem wave_apply (g : Lifted) (ψ : Shell m → V) (p : Shell m) :
    wave k move D g ψ p =
      phase g.shift p • induced k (representatives k move) (carries k move) D g.linear ψ p := rfl

theorem wave_one : wave k move D 1 = 1 := by
  ext ψ p
  rw [wave_apply,induced_apply]
  change phase 0 p • D (wignerElement _ _ _ 1 ((1:Spinor)⁻¹ • p)) (ψ ((1:Spinor)⁻¹ • p)) = ψ p
  rw [phase_zero,one_smul,wignerElement_one,map_one,inv_one,one_smul,Module.End.one_apply]

theorem wave_mul (g h : Lifted) :
    wave k move D (g*h) = wave k move D g * wave k move D h := by
  ext ψ p
  rw [Module.End.mul_apply,wave_apply,wave_apply]
  change phase (g.shift + matrix g.linear *ᵥ h.shift) p •
    induced k (representatives k move) (carries k move) D (g.linear*h.linear) ψ p = _
  rw [phase_law,induced_mul,Module.End.mul_apply,induced_apply,induced_apply _ _ _ _ g.linear
    (wave k move D h ψ),wave_apply,map_smul,mul_smul]

def particle : Lifted →* Module.End ℂ (Shell m → V) where
  toFun := wave k move D
  map_one' := wave_one k move D
  map_mul' := wave_mul k move D

theorem translation (a : Four) (ψ : Shell m → V) (p : Shell m) :
    particle k move D ⟨a,1⟩ ψ p = phase a p • ψ p := by
  change phase a p • induced k (representatives k move) (carries k move) D 1 ψ p = _
  rw [induced_one,Module.End.one_apply]

theorem reference (h : MulAction.stabilizer Spinor k) (ψ : Shell m → V) :
    particle k move D ⟨0,h.1⟩ ψ k = D h (ψ k) := by
  change phase 0 k • induced k (representatives k move) (carries k move) D h.1 ψ k = _
  rw [phase_zero,one_smul,induced_stabilizer _ _ _ _ (at_base k move)]

end Algebra

section Norm
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem length (k : Shell m) (move : ∀ p, ∃ A : Spinor, A • k = p)
    (D : MulAction.stabilizer Spinor k →* Module.End ℂ V)
    (hD : ∀ h v, ‖D h v‖ = ‖v‖) (g : Lifted) (ψ : Shell m → V) (p : Shell m) :
    ‖particle k move D g ψ p‖ = ‖ψ (g.linear⁻¹ • p)‖ := by
  change ‖wave k move D g ψ p‖ = _
  rw [wave_apply,norm_smul,norm_phase,one_mul,induced_apply,hD]

variable (hm : 0 < m) (D : SpinLittle.Massive hm →* Module.End ℂ V)
variable (hD : ∀ h v, ‖D h v‖ = ‖v‖)
include hD

theorem total_probability (g : Lifted) (ψ : Shell m → V) :
    (∫ v, (energyOf m v)⁻¹ * ‖particle (rest hm) (massive hm) D g ψ (shellPoint hm v)‖ ^ 2) =
    ∫ v, (energyOf m v)⁻¹ * ‖ψ (shellPoint hm v)‖ ^ 2 := by
  simp_rw [length _ _ D hD]
  exact integral_shell_invariant hm (project g.linear⁻¹).1 (fun p => ‖ψ p‖ ^ 2)

theorem integrable_iff (g : Lifted) (ψ : Shell m → V) :
    Integrable (fun v => (energyOf m v)⁻¹ *
      ‖particle (rest hm) (massive hm) D g ψ (shellPoint hm v)‖ ^ 2) ↔
      Integrable (fun v => (energyOf m v)⁻¹ * ‖ψ (shellPoint hm v)‖ ^ 2) := by
  simp_rw [length _ _ D hD]
  exact integrable_shell_invariant hm (project g.linear⁻¹).1 (fun p => ‖ψ p‖ ^ 2)

end Norm

/-- A massless helicity n/2 on the actual light-ray stabilizer in SL(2,ℂ). -/
def helicity (n : ℤ) : SpinLittle.Light →* Module.End ℂ ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    (Units.coeHom ℂ |>.comp ((HelicityCover.spin n).comp SpinLittle.identify))

theorem helicity_apply (n : ℤ) (h : SpinLittle.Light) (z : ℂ) :
    helicity n h z = (HelicityCover.spin n (SpinLittle.identify h) : ℂ) * z := rfl

theorem norm_helicity (n : ℤ) (h : SpinLittle.Light) (z : ℂ) : ‖helicity n h z‖ = ‖z‖ := by
  rw [helicity_apply,norm_mul,HelicityCover.norm_spin,one_mul]

def lightParticle (n : ℤ) : Lifted →* Module.End ℂ (Shell 0 → ℂ) :=
  particle lightRay massless (helicity n)

theorem light_length (n : ℤ) (g : Lifted) (ψ : Shell 0 → ℂ) (p : Shell 0) :
    ‖lightParticle n g ψ p‖ = ‖ψ (g.linear⁻¹ • p)‖ :=
  length _ _ _ (norm_helicity n) _ _ _

/-- For the standard momentum the null shear drops out. Only the turn remains. -/
theorem light_at_ray (n : ℤ) (a b t : ℝ) (ψ : Shell 0 → ℂ) :
    lightParticle n ⟨0,SpinLift.shear a b * SpinLift.rot t⟩ ψ lightRay =
      Complex.exp (-((n:ℂ)/2*t)*I) * ψ lightRay := by
  have h : HelicityCover.spin n (HelicityCover.translation a b) = 1 := by
    change (1 : ℂˣ) ^ (-n) = 1
    exact one_zpow _
  refine (reference lightRay massless (helicity n) (SpinLittle.move a b t) ψ).trans ?_
  rw [helicity_apply,SpinLittle.identify_move,map_mul,h,one_mul,HelicityCover.spin_turn]
end
end FromAxioms.SpinWave
