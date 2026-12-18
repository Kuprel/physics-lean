import math.PhotonCorrelations

/-!
# Adjoint operation and positivity for the photon field

Complex conjugation exchanges the two spinor sheets. Conjugating a
positive-frequency packet gives precisely the negative-frequency
pairing with the other sheet, including for non-real Schwartz tests.
-/
namespace Theory.MaxwellReadings
noncomputable section
open MeasureTheory Filter Matrix SpinFrame SpinPoincare MaxwellModes
open scoped InnerProductSpace ComplexConjugate SchwartzMap

/-- Complex conjugation of the underlying real electromagnetic tensor. -/
def adjointTest (f : Test) : Test := fun b i j =>
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (f (!b) i j)

theorem adjoint_apply (f : Test) (b : Bool) (i j : Fin 2) (x : Four) :
    adjointTest f b i j x = conj (f (!b) i j x) := rfl

theorem adjoint_involutive : Function.Involutive adjointTest := by
  intro f
  funext b i j
  exact SchwartzMap.ext fun x => by rw [adjoint_apply,adjoint_apply,Bool.not_not,starRingEnd_self_apply]

theorem fourier_adjoint (f : Test) (b : Bool) (p : Point) (i j : Fin 2) :
    fourier (adjointTest f) b 1 p i j = conj (fourier f (!b) (-1) p i j) := by
  simp only [fourier,of_apply,← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp [adjoint_apply,← Complex.exp_conj]

theorem amplitude_adjoint (f : Test) (b : Bool) (p : Point) :
    amplitude (adjointTest f) b 1 p = conj (amplitude f (!b) (-1) p) := by
  have sheet_eq (i : Fin 2) : conj (sheet (!b) p i) = sheet b p i := by
    cases b <;> simp [sheet]
  simp only [amplitude,trace,diag_apply,Matrix.mul_apply,strength,vecMulVec_apply,
    fourier_adjoint,map_sum,map_mul,sheet_eq]

private theorem spin_swap (g : Lifted) (b : Bool) (i j : Fin 2) :
    conj (spin g (!b) i j) = spin g b i j := by
  cases b <;> simp [spin]

variable {ρ : Lifted →* (Test ≃ₗ[ℂ] Test)}

/-- The real tests form an invariant family, regardless of which lift is used. -/
theorem CovariantTests.adjoint (h : CovariantTests ρ) (g : Lifted) (f : Test) :
    ρ g (adjointTest f) = adjointTest (ρ g f) := by
  have back (u : Test) (a : Bool) (x : Four) : matrixAt (ρ g u) a x =
      (spin g⁻¹ a)ᵀ * matrixAt u a (event g⁻¹ x) * spin g⁻¹ a := by
    have eq := h g⁻¹ (ρ g u) a x
    have inv : ρ g⁻¹ (ρ g u) = u := by
      change (ρ g⁻¹ * ρ g) u = u
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    rw [inv] at eq
    exact eq.symm
  funext b i j
  apply SchwartzMap.ext
  intro x
  rw [adjoint_apply]
  change matrixAt (ρ g (adjointTest f)) b x i j = conj (matrixAt (ρ g f) (!b) x i j)
  rw [back,back]
  simp only [Matrix.mul_apply,transpose_apply,matrixAt,of_apply,adjoint_apply,
    map_sum,map_mul,spin_swap]

abbrev Modes := PiLp 2 (fun _ : Bool => MaxwellPackets.H)
def excitation (D : Detector) (f : Test) : Modes := WithLp.toLp 2 (D.emit f)

variable {D : Detector}

/-- Absorption is fixed on every mode by emission on the adjoint test. -/
theorem absorption_inner {f : Test}
    (emit : ∀ b, ∀ᵐ p ∂MaxwellPackets.μ,
      D.emit (adjointTest f) b p = amplitude (adjointTest f) b 1 p)
    (absorb : ∀ y, D.absorb f y =
      ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ)
    (y : PhotonField.One) :
    D.absorb f y = ⟪excitation D (adjointTest f), WithLp.toLp 2 y⟫_ℂ := by
  rw [absorb,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro b _
  change _ = ⟪D.emit (adjointTest f) b, y b⟫_ℂ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [emit b] with p hp
  rw [RCLike.inner_apply',hp,amplitude_adjoint,starRingEnd_self_apply,mul_comm]

theorem positive_pair
    (emit : ∀ f b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p)
    (absorb : ∀ f y, D.absorb f y =
      ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ) (f : Test) :
    correlation D [adjointTest f,f] = (‖excitation D f‖ : ℂ)^2 := by
  rw [two,absorption_inner (emit _) (absorb _),adjoint_involutive f]
  change ⟪excitation D f,excitation D f⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K]
  simp

theorem adjoint_sum (f k : Test) : adjointTest (f+k) = adjointTest f + adjointTest k := by
  funext b i j
  apply SchwartzMap.ext
  intro x
  simp [adjoint_apply]

theorem adjoint_difference (f k : Test) :
    adjointTest (f-k) = adjointTest f - adjointTest k := by
  rw [eq_sub_iff_add_eq,← adjoint_sum,sub_add_cancel]

theorem adjoint_scale (c : ℂ) (f : Test) : adjointTest (c • f) = conj c • adjointTest f := by
  funext b i j
  apply SchwartzMap.ext
  intro x
  simp [adjoint_apply]

def realTests : Submodule ℝ Test where
  carrier := {f | adjointTest f = f}
  zero_mem' := by
    change adjointTest 0 = 0
    funext b i j
    exact SchwartzMap.ext fun x => by simp [adjoint_apply]
  add_mem' := fun {f k} hf hk => (adjoint_sum f k).trans (congrArg₂ (· + ·) hf hk)
  smul_mem' := by
    intro c f hf
    change adjointTest (c • f) = c • f
    rw [← Complex.coe_smul,adjoint_scale,Complex.conj_ofReal,show adjointTest f = f from hf]

theorem real_fixed (f : realTests) : adjointTest f.val = f.val := f.property

def frameTest (tests : CovariantTests ρ) (g : Lifted) (f : realTests) : realTests :=
  ⟨ρ g f.val,by
    change adjointTest _ = _
    rw [← tests.adjoint,real_fixed]⟩

theorem inner_real
    (emit : ∀ f b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p)
    (absorb : ∀ f y, D.absorb f y =
      ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ)
    (f k : realTests) :
    ⟪excitation D f, excitation D k⟫_ℂ = D.absorb f (D.emit k) := by
  rw [absorption_inner (emit _) (absorb _),real_fixed]
  rfl

/-- One of the two real quadratures of an excited complex test must be active. -/
theorem real_excitation {f : Test} (h : D.emit f ≠ 0) :
    ∃ u : realTests, excitation D u ≠ 0 := by
  let x : realTests := ⟨f + adjointTest f,by
    change adjointTest _ = _
    rw [adjoint_sum,adjoint_involutive f,add_comm]⟩
  let y : realTests := ⟨Complex.I • (f - adjointTest f),by
    change adjointTest _ = _
    rw [adjoint_scale,adjoint_difference,adjoint_involutive f,Complex.conj_I,
      neg_smul,← smul_neg,neg_sub]⟩
  by_contra! zero
  have vanish (u : realTests) : D.emit u = 0 :=
    congrArg WithLp.ofLp (zero u)
  have plus : D.emit f + D.emit (adjointTest f) = 0 := by rw [← map_add]; exact vanish x
  have minus : Complex.I • (D.emit f - D.emit (adjointTest f)) = 0 := by
    rw [← map_sub,← map_smul]; exact vanish y
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp minus).resolve_left Complex.I_ne_zero)
  rw [← eq,← two_smul ℂ] at plus
  exact h ((smul_eq_zero.mp plus).resolve_left (by norm_num))

end
end Theory.MaxwellReadings
