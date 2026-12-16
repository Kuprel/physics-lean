import FromAxioms.MassiveSpinorField

/-!
# Opposite charges from a single field character

Allow independent sector charges. Assume the vacuum and its dual are
invariant and the field transforms by a single phase. Acting on the
vacuum reads off the antiparticle charge. Acting on the particle sector
and taking the vacuum component then determines the particle charge.
No transformation law for the adjoint is needed.
-/
namespace FromAxioms.AntiparticleCharge
noncomputable section
open MassiveModes SpectralBoost

def phase (q t : ℝ) : ℂ := Complex.exp ((q:ℂ) * t * Complex.I)

theorem opposite_of_phase {p a : ℝ} (h : ∀ t, phase a t * phase p t = 1) : a = -p := by
  by_contra hn
  have hs : a + p ≠ 0 := mt eq_neg_of_add_eq_zero_left hn
  specialize h (Real.pi/(a+p))
  rw [phase,phase,← Complex.exp_add,← add_mul,← add_mul,← Complex.ofReal_add,
    ← Complex.ofReal_mul,mul_div_cancel₀ _ hs,Complex.exp_pi_mul_I] at h
  norm_num at h

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The field F removes a particle or creates an antiparticle. The state
G Ω is a particle, F Ω is an antiparticle. Their charges p and a are
independent real numbers in the hypotheses. -/
structure Action (Ω : E) (ω : Module.Dual ℂ E) (F G : Module.End ℂ E) (p a : ℝ) where
  U : ℝ → Module.End ℂ E
  character : ℝ → ℂ
  fixes : ∀ t, U t Ω = Ω
  invariant : ∀ t w, ω (U t w) = ω w
  covariant : ∀ t w, U t (F w) = character t • F (U t w)
  particle : ∀ t, U t (G Ω) = phase p t • G Ω
  anti : ∀ t, U t (F Ω) = phase a t • F Ω

theorem opposite {Ω : E} {ω : Module.Dual ℂ E} {F G : Module.End ℂ E} {p a : ℝ}
    (A : Action Ω ω F G p a) (h₁ : ω (F (G Ω)) ≠ 0) (h₂ : ω (G (F Ω)) ≠ 0) : a = -p := by
  have hf : F Ω ≠ 0 := fun h => h₂ (by rw [h,map_zero,map_zero])
  apply opposite_of_phase
  intro t
  have he := A.anti t
  rw [A.covariant,A.fixes] at he
  have hv := A.invariant t (F (G Ω))
  rw [A.covariant,A.particle,map_smul F,smul_smul,map_smul,smul_eq_mul,
    (smul_left_injective ℂ hf) he] at hv
  exact mul_right_cancel₀ h₁ (hv.trans (one_mul _).symm)

end

variable {m ε p a : ℝ} {κ lam : ℂ}

theorem packet_nonzero (m : ℝ) (he : 0 < ε) : LocalSpin.W (spectrum m) ε 0 ≠ 0 := by
  rw [LocalSpin.regularized _ he,pow_zero,one_mul]
  apply Complex.ofReal_ne_zero.mpr
  exact (positive m (by unfold LocalSpin.radius; positivity)).ne'

theorem scalar (m : ℝ) (he : 0 < ε) (hk : κ ≠ 0) (hl : lam ≠ 0)
    (A : Action 1 FieldPolynomials.vacuum.toLinearMap
      (ScalarField.phi κ lam (MassiveScalar.packet m he 0))
      (ScalarField.phiStar κ lam (MassiveScalar.packet m he 0)) p a) :
    a = -p := by
  apply opposite A
  · simp only [AlgHom.toLinearMap_apply, ScalarField.phi, ScalarField.phiStar,
      FieldPolynomials.two_point]
    rw [(ScalarField.contractions κ lam _ _).1, MassiveScalar.packet_inner,sub_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (packet_nonzero m he)
  · simp only [AlgHom.toLinearMap_apply, ScalarField.phi, ScalarField.phiStar,
      FieldPolynomials.two_point]
    rw [(ScalarField.contractions κ lam _ _).2, MassiveScalar.packet_inner,sub_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (packet_nonzero m he)

theorem spinor (hm : 0 < m) (he : 0 < ε) (hk : κ ≠ 0) (hl : lam ≠ 0) (i : Fin 2)
    (A : Action 1 ChargedExterior.vacuum.toLinearMap
      (MassiveSpinorField.field hm he κ lam 0 (.inl i))
      (MassiveSpinorField.fieldStar hm he κ lam 0 (.inr i)) p a) :
    a = -p := by
  have hn := Complex.ofReal_ne_zero.mpr hm.ne'
  have h := MassiveSpinorField.orderings hm he κ lam 0 i
  apply opposite A
  · rw [AlgHom.toLinearMap_apply,h.1,neg_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (mul_ne_zero hn (packet_nonzero m he))
  · rw [AlgHom.toLinearMap_apply,h.2]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (mul_ne_zero (neg_ne_zero.mpr hn) (packet_nonzero m he))

end
end FromAxioms.AntiparticleCharge
