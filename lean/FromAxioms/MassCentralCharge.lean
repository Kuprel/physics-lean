import FromAxioms.GalileanPackets

/-!
# The mass central charge

Use generators with U(s) = exp(i s G). The two orders of a boost and
a space translation differ by a scalar on every packet. Differentiating
the limiting transformations gives the same coefficient in the Lie
algebra, including its sign.
-/

namespace FromAxioms.MassCentralCharge

open Matrix GalileanKinematics GalileanPackets
open QuantumField (phase phase_add phase_derivative)
open scoped ContDiff
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {m : ℝ}

/-- Multiplication law including the boost of the second space-time
displacement and the scalar multiplier. -/
theorem compose (hm : 0 < m) (u v a b : Momentum) (t s : ℝ) (f : Momentum → V) :
    galilean m u a t (galilean m v b s f) =
      phase (-m * (u ⬝ᵥ b) - m / 2 * (u ⬝ᵥ u) * s) •
        galilean m (u + v) (a + b + s • u) (t+s) f := by
  funext p
  simp only [Pi.smul_apply, galilean, smul_smul, ← phase_add, smul_add, ← sub_sub]
  congr 2
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    dotProduct_add, smul_eq_mul, dotProduct_comm u p]
  field_simp
  ring

def boost (m : ℝ) (u : Momentum) (f : Momentum → V) (p : Momentum) := f (p - m • u)

def translate (a : Momentum) (f : Momentum → V) (p : Momentum) := phase (p ⬝ᵥ a) • f p

theorem factors (m : ℝ) (u a : Momentum) (f : Momentum → V) :
    galilean m u a 0 f = translate a (boost m u f) := by
  funext p
  simp [galilean,translate,boost]

/-- The boost–translation group commutator is central. -/
theorem weyl (m : ℝ) (u a : Momentum) (f : Momentum → V) :
    boost m u (translate a f) = phase (-m * (u ⬝ᵥ a)) • translate a (boost m u f) := by
  funext p
  simp only [Pi.smul_apply, boost, translate, smul_smul, ← phase_add, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, neg_mul]
  rw [sub_eq_neg_add (p ⬝ᵥ a)]

theorem group_commutator (m : ℝ) (u a : Momentum) (f : Momentum → V) :
    boost m u (translate a (boost m (-u) (translate (-a) f))) =
      phase (-m * (u ⬝ᵥ a)) • f := by
  rw [weyl]
  have e (g : Momentum → V) : boost m u (boost m (-u) g) = g := by
    funext p
    simp [boost]
  rw [e]
  funext p
  simp only [Pi.smul_apply, translate, dotProduct_neg]
  rw [smul_smul (phase (p ⬝ᵥ a)), ← phase_add, add_neg_cancel]
  simp [QuantumField.phase]

def momentum (a : Momentum) (f : Momentum → V) (p : Momentum) : V :=
  (p ⬝ᵥ a) • f p

def generator (m : ℝ) (u : Momentum) (f : Momentum → V) (p : Momentum) : V :=
  Complex.I • (m • fderiv ℝ f p u)

theorem translation_derivative (a p : Momentum) (f : Momentum → V) :
    HasDerivAt (fun s : ℝ => translate (s • a) f p)
      (Complex.I • momentum a f p) 0 := by
  have h := (phase_derivative ((hasDerivAt_id' (0:ℝ)).mul_const (p ⬝ᵥ a))).smul_const (f p)
  simpa [translate, dotProduct_smul, momentum, QuantumField.phase, mul_smul,
    smul_comm Complex.I (p ⬝ᵥ a)] using h

theorem boost_derivative (m : ℝ) (u p : Momentum) {f : Momentum → V}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s : ℝ => boost m (s • u) f p)
      (Complex.I • generator m u f p) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (m • u)).const_sub p
  have h' : HasFDerivAt f (fderiv ℝ f p) (p - (0:ℝ) • m • u) := by simpa using hf.hasFDerivAt
  simpa [Function.comp_def, boost, generator, smul_comm m, Complex.I_mul_I,
    smul_smul Complex.I Complex.I] using h'.comp_hasDerivAt 0 h

private def component (a : Momentum) : Momentum →L[ℝ] ℝ :=
  { toFun := fun p => p ⬝ᵥ a
    map_add' := fun p q => add_dotProduct p q a
    map_smul' := fun s p => smul_dotProduct s p a
    cont := by unfold dotProduct; fun_prop }

/-- With ℏ = 1 the infinitesimal commutator is i m times the pairing
of the boost direction and the translation direction. -/
theorem commutator (m : ℝ) (u a p : Momentum) {f : Momentum → V}
    (hf : DifferentiableAt ℝ f p) :
    generator m u (momentum a f) p - momentum a (generator m u f) p =
      (Complex.I * (m : ℂ) * ((u ⬝ᵥ a : ℝ) : ℂ)) • f p := by
  have h := ((component a).hasFDerivAt.smul hf.hasFDerivAt).fderiv
  change fderiv ℝ (momentum a f) p = _ at h
  unfold generator
  rw [h]
  change Complex.I • (m • ((p ⬝ᵥ a) • fderiv ℝ f p u + (u ⬝ᵥ a) • f p)) -
    (p ⬝ᵥ a) • (Complex.I • m • fderiv ℝ f p u) = _
  rw [smul_add, smul_add, smul_comm m (p ⬝ᵥ a), smul_comm Complex.I (p ⬝ᵥ a),
    add_sub_cancel_left, mul_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem mass_central_charge (m : ℝ) (i j : Fin 3) {f : Momentum → V}
    (hf : ContDiff ℝ ∞ f) :
    generator m (Pi.single i 1) (momentum (Pi.single j 1) f) -
      momentum (Pi.single j 1) (generator m (Pi.single i 1) f) =
      if i = j then (Complex.I * (m : ℂ)) • f else 0 := by
  funext p
  rw [Pi.sub_apply, commutator m _ _ p (hf.differentiable (by simp) p)]
  by_cases e : i = j
  · subst j
    simp
  · simp [e, Ne.symm e]

end
end FromAxioms.MassCentralCharge
