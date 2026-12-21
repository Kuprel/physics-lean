import math.WallMesh
import math.WallEnvelope

/-!
# The conditional second moment as an integral of a stable expression

All inputs to the calculation are unnormalized. A is the set
of hidden links. Both the inner and outer averages are Haar
averages. The partition function only appears in the identity
relating the answer to the normalized score.
-/
namespace Theory.WallIntegral
noncomputable section
set_option autoImplicit false
open WilsonResampling MeasureTheory WallMesh WallEnvelope

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  {A : Set I} {D f : C(I → G,ℝ)} (hd : ∀ x, 0 < D x) {M δ : ℝ}

def component (A : Set I) (f : C(I → G,ℝ)) : C(I → G,ℝ) :=
  let R := resample μ D hd A f
  prior μ A D * (R * R)

theorem bounded (A : Set I) (b : ∀ x, |f x| ≤ M) (x : I → G) :
    |resample μ D hd A f x| ≤ M := by
  rw [resample_apply,abs_div,abs_of_pos (prior_pos μ A hd x),div_le_iff₀ (prior_pos μ A hd x),
    prior_apply,prior_apply,← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono (int_cont μ (inner A (D*f) x)).abs ((int_cont μ (inner A D x)).const_mul M)
  intro z
  change |D (mask A z*x)*f (mask A z*x)| ≤ M*D (mask A z*x)
  rw [abs_mul,abs_of_pos (hd _),mul_comm]
  exact mul_le_mul_of_nonneg_right (b _) (hd _).le

theorem point (A : Set I) (p : 0 ≤ M) (b : ∀ x, |f x| ≤ M) (x : I → G) :
    component μ hd A f x = envelope M (prior μ A D x) (prior μ A (D*f) x) := by
  have e : prior μ A (D*f) x = prior μ A D x * resample μ D hd A f x := by
    rw [resample_apply,mul_div_cancel₀ _ (prior_pos μ A hd x).ne']
  exact (exact_value p (prior_pos μ A hd x).le e (bounded μ hd A b x)).symm

theorem covers {n : ℕ} {u : Fin n → I → G}
    (p : 0 ≤ M) (b : ∀ x, |f x| ≤ M) (d : 0 ≤ δ) (h : Good D (D*f) A u δ) :
    HaarGrid.Covers (component μ hd A f) u ((M^2+2*M)*δ) := by
  intro x
  obtain ⟨i,j,k,_⟩ := h x
  have t : near (component μ hd A f) ((M^2+2*M)*δ) x (u i) := by
    intro l r
    rw [point μ hd A p b,point μ hd A p b]
    exact stable p d (contract μ j A l r) (contract μ k A l r)
  exact ⟨i,fun y => by simpa only [one_mul] using t 1 y,
    fun y => by simpa only [mul_one] using t y 1⟩

theorem average [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (A : Set I) (f : C(I → G,ℝ)) :
    let R := resample μ D hd A f
    (∫ x, component μ hd A f x ∂μ) = (∫ x, D x ∂μ) * mean μ D (R*R) := by
  intro R
  have u := resample_outside μ D hd A f
  have h : Uses Aᶜ (R*R) := by
    intro x y e
    simp only [ContinuousMap.mul_apply,R,u _ _ e]
  change (∫ x, (prior μ A D * (R*R)) x ∂μ) =
    (∫ x, D x ∂μ)*((∫ x, (D*(R*R)) x ∂μ) / (∫ x, D x ∂μ))
  rw [← prior_product μ A h,prior_integral,mul_div_cancel₀ _ (partition_pos μ D hd).ne']

end
end Theory.WallIntegral
