import math.MassKernel
import math.MassRatio

/-!
# A two-way test at separated Euclidean points for U26

Only the nonnegative invariant-mass representation and convergence of
the integrals at the sampled times are used. In particular there is
no assumption about the rate of decay of the measured correlation.
-/
namespace Theory.MassProfile
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Real

structure Represents (F : ℝ → ℝ) (μ : Measure ℝ) : Prop where
  support : μ (Iio 0) = 0
  integrable : ∀ n : ℕ, Integrable (kernel (n+1:ℝ)) μ
  value : ∀ n : ℕ, F (n+1:ℝ) = ∫ x, kernel (n+1:ℝ) x ∂μ

def test (F : ℝ → ℝ) (m η : ℝ) :=
  ∃ w C, 0 < w ∧ 0 < C ∧ ∃ᶠ n : ℕ in atTop,
    |F (n+1:ℝ) / kernel (n+1:ℝ) m - w| ≤ C*exp (-η*(n+1:ℝ))

variable {μ : Measure ℝ} {F : ℝ → ℝ} {x m η : ℝ}

theorem term_eq (p : 0 ≤ x) (n : ℕ) :
    term 0 n x = ((n+1:ℝ)*√(n+1:ℝ))*kernel (n+1:ℝ) x := by
  have q : 0 < (n+1:ℝ) := by positivity
  rw [term,MassLaplace.weight,step,kernel_eq p q,zero_sub,neg_mul,neg_mul,mul_comm x]
  field_simp

theorem Represents.finite (r : Represents F μ) : finite μ := by
  intro n
  refine ((r.integrable n).const_mul ((n+1:ℝ)*√(n+1:ℝ))).congr ?_
  filter_upwards [MassLaplace.supported.mp r.support] with x p
  exact (term_eq p n).symm

theorem Represents.scaled_eq (r : Represents F μ) (m : ℝ) (n : ℕ) :
    scaled μ m n = exp (m*(n+1:ℝ)) * ((n+1:ℝ)*√(n+1:ℝ)) * F (n+1:ℝ) := by
  conv_lhs => rw [← zero_add m,shift]
  rw [mul_assoc,r.value,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [MassLaplace.supported.mp r.support] with x p
  exact term_eq p n

theorem Represents.ratio_eq (r : Represents F μ) (p : 0 < m) (n : ℕ) :
    ratio μ m n = F (n+1:ℝ) / kernel (n+1:ℝ) m := by
  have b : 0 < (n+1:ℝ) := by positivity
  have c := profile_pos m n
  rw [ratio,r.scaled_eq,kernel_eq p.le b,neg_mul,Real.exp_neg,mul_comm (n+1:ℝ) m]
  change _ = _ / ((exp (m*(n+1:ℝ)))⁻¹/((n+1:ℝ)*√(n+1:ℝ))*profile m (step n))
  field_simp

theorem test_iff (r : Represents F μ) (p : 0 < m) (d : 0 < η) :
    MassLaplace.isolated μ m η ↔ test F m η := by
  simp only [criterion r.finite p d,fits,r.ratio_eq p,test]

theorem point_criterion {M : Type*} (S : M → Set ℝ) (ρ : M → Measure ℝ)
    (f : M → ℝ → ℝ) (r : ∀ i, Represents (f i) (ρ i)) :
    UnsolvedTargets.lightestScalarGlueball S ρ ↔
      ∃ i m η, 0 < m ∧ 0 < η ∧ 0 ∈ S i ∧ S i ⊆ Ici 0 ∧ IsLeast (S i ∩ Ioi 0) m ∧
        test (f i) m η := by
  constructor
  · rintro ⟨i,m,η,p,d,z,u,l,g⟩
    exact ⟨i,m,η,p,d,z,u,l,(test_iff (r i) p d).mp g⟩
  rintro ⟨i,m,η,p,d,z,u,l,g⟩
  exact ⟨i,m,η,p,d,z,u,l,(test_iff (r i) p d).mpr g⟩

end
end Theory.MassProfile
