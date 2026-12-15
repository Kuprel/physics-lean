import FromAxioms.LightModes
import FromAxioms.CyclicMatch

/-!
# Exhaustion of massless internal actions

The diagonal coefficient of a single rotation eigenvector determines
the whole irreducible action. The zero radius gives a one-dimensional
character. Every positive radius gives the circle model with the
full-turn sign fixed by the parity of the weight.
-/

namespace FromAxioms.LightExhaustion
open MeasureTheory SpinLittle LittleCyclic ContinuousSpin LightPlane
open CircleWeight ShearRadius RadialAverage CyclicMatch
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Unitary ↥Light H} {n : ℤ}

theorem normalize {x : H} (e : Weight V n x) (nx : x ≠ 0) {c : ℝ} (p : 0 < c) :
    ∃ y, Weight V n y ∧ y ≠ 0 ∧ inner ℂ y y = (c:ℂ) := by
  let a := Real.sqrt c / ‖x‖
  let y := (a:ℂ) • x
  have h := norm_pos_iff.mpr nx
  have u : 0 < a := by unfold a; positivity
  have d : ‖y‖ = Real.sqrt c := by
    rw [show y = _ from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u]
    exact div_mul_cancel₀ _ h.ne'
  refine ⟨y,?_,fun z => (Real.sqrt_pos.mpr p).ne' (d.symm.trans (by rw [z,norm_zero])),?_⟩
  · intro z
    unfold y
    rw [map_smul,e,smul_comm]
  · rw [inner_self_eq_norm_sq_to_K,d]
    change (↑(Real.sqrt c):ℂ)^2 = _
    rw [← Complex.ofReal_pow,Real.sq_sqrt p.le]

theorem split {x : H} (e : Weight V n x) (A : Light) :
    inner ℂ x (V A x) = mode n (root A) * inner ℂ x (S V (offset A) x) := by
  have f : V A x = V (shear (offset A)) (V (rotation (root A)) x) := by
    change _ = (V _ * V _) x
    rw [← map_mul,LightPlane.factor]
  rw [f,e,map_smul,inner_smul_right]
  rfl

theorem mean_zero (u : ℂ) : mean 0 u = (σ.real Set.univ:ℂ) := by
  simp [mean,kernel,integral_const,Complex.real_smul]

variable [CompleteSpace H] [Nontrivial H]

theorem classify (strong : ∀ x, Continuous fun A => V A x) (cyc : Cyclic V) :
    (∃ n : ℤ, Matches V (SpinWave.helicity n)) ∨
    ∃ (r : ℝ) (_ : 0 < r) (s : Bool), Matches (K := Fiber) V (D r s) := by
  obtain ⟨n,x,e,nx⟩ := exists_weight strong
  obtain ⟨r,hr,h⟩ := coefficients strong cyc
  have p : 0 < σ.real Set.univ := measureReal_univ_pos
  have nz : (σ.real Set.univ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  rcases hr.eq_or_lt with z|pos
  · subst r
    obtain ⟨y,b,ny,ip⟩ := normalize e nx zero_lt_one
    refine .inl ⟨-n,recognize cyc (SpinWave.helicity (-n)) (SpinWave.norm_helicity _)
      y ny 1 (total_of_cyclic (SpinIrrep.cyclic SpinIrrep.scalar_simple) one_ne_zero) ?_⟩
    intro A
    have eq := h n y b (offset A)
    rw [mean_zero,ip,Complex.ofReal_one,mul_one] at eq
    rw [split b,LightModes.helicity,mul_left_cancel₀ nz (eq.trans (mul_one _).symm),mul_one]
  · obtain ⟨y,b,ny,ip⟩ := normalize e nx p
    obtain ⟨s,k,d⟩ := LightModes.parity n
    refine .inr ⟨r,pos,s,recognize (K := Fiber) cyc (D r s) (norm_D r s)
      y ny (LightModes.wave k)
      (total_of_cyclic (CircleSpectrum.cyclic pos s) (LightModes.nonzero k)) ?_⟩
    intro A
    have eq := h n y b (offset A)
    rw [ip,mul_comm (mean _ _)] at eq
    rw [split b,LightModes.circle,d,mul_left_cancel₀ nz eq]

end
end FromAxioms.LightExhaustion
