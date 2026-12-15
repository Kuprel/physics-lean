import FromAxioms.ShearRadius

/-!
# The model coefficients at a light ray

Every integer rotation weight occurs in precisely one choice of
full-turn sign in the positive-radius circle model. At zero radius
the same weight occurs in the corresponding helicity character.
-/

namespace FromAxioms.LightModes
open MeasureTheory Filter SpinLittle ContinuousSpin LightPlane
open CircleWeight ShearRadius ComplexConjugate
noncomputable section

theorem helicity (n : ℤ) (A : Light) :
    inner ℂ (1:ℂ) (SpinWave.helicity (-n) A 1) = mode n (root A) := by
  rw [RCLike.inner_apply,SpinWave.helicity_apply,map_one,mul_one,mul_one,mode_apply]
  simp only [HelicityCover.spin,MonoidHom.comp_apply,zpowGroupHom_apply,
    Units.val_zpow_eq_zpow_val,neg_neg]
  rfl

def index (s : Bool) (k : ℤ) := (if s then 1 else 0) + (-2)*k

theorem parity (n : ℤ) : ∃ s k, index s k = n := by
  rcases Int.emod_two_eq_zero_or_one n with e|e
  · exact ⟨false,-(n/2),by simp [index]; omega⟩
  · exact ⟨true,-(n/2),by simp [index]; omega⟩

theorem middle (k : ℤ) (A : Light) :
    mode k (spin A) = mode ((-2)*k) (root A) := by
  change (↑((spin A)^k):ℂ) = ↑((root A)^((-2)*k))
  rw [zpow_mul]
  simp [spin]

theorem sign (s : Bool) (k : ℤ) (A : Light) :
    (if s then entry A else 1) * mode k (spin A) = mode (index s k) (root A) := by
  rw [middle,index,mode_apply,mode_apply,zpow_add₀ (Circle.coe_ne_zero _)]
  cases s <;> simp
  exact .inl rfl

theorem mem (k : ℤ) : MemLp (⇑(mode k)) 2 σ :=
  MemLp.of_bound (mode k).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun z => (length k z).le)

def wave (k : ℤ) : Fiber := (mem k).toLp _

theorem sample (k : ℤ) : ⇑(wave k) =ᵐ[σ] ⇑(mode k) := (mem k).coeFn_toLp

theorem nonzero (k : ℤ) : wave k ≠ 0 := by
  intro h
  obtain ⟨z,a,b⟩ := ((sample k).and (Lp.eq_zero_iff_ae_eq_zero.mp h)).exists
  have e : mode k z = 0 := a.symm.trans b
  have v := length k z
  simp [e] at v

theorem circle (r : ℝ) (s : Bool) (k : ℤ) (A : Light) :
    inner ℂ (wave k) (D r s A (wave k)) = mode (index s k) (root A) * mean r (offset A) := by
  rw [L2.inner_def,mean,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [sample k,D_ae r s A (wave k),
    (measurePreserving_mul_left σ (spin A)).quasiMeasurePreserving.ae (sample k)] with z a b c
  rw [a,b,c,RCLike.inner_apply,CircleWeight.mul,← sign]
  have d : mode k z * conj (mode k z) = 1 := by
    rw [mul_comm,Complex.conj_mul',length]
    norm_num
  change (if s then entry A else 1) * kernel r (offset A) z *
    (mode k (spin A) * mode k z) * conj (mode k z) = _
  linear_combination (if s then entry A else 1) * kernel r (offset A) z * mode k (spin A) * d

end
end FromAxioms.LightModes
