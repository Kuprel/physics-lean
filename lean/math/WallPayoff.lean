import math.HaarCertificate
import math.WallProjection

/-!
# Certifying a score against a reflection norm without integration

The payoff contains the unnormalized Gibbs weight, two readings of
the detector score and a multiple of the target reflection product.
A finite combination of translates is positive everywhere exactly
when the score clears the prescribed fraction strictly.
-/
namespace Theory.WallPayoff
noncomputable section
set_option autoImplicit false
open MeasureTheory WilsonPairing WilsonResampling

section
variable {X : Type} [TopologicalSpace X]

def pair (θ : C(X,X)) (f g : C(X,ℂ)) : C(X,ℝ) :=
  ⟨fun x => (star (f (θ x)) * g x).re,
    Complex.continuous_re.comp ((f.continuous.comp θ.continuous).star.mul g.continuous)⟩

def excess (θ : C(X,X)) (F f a : C(X,ℂ)) (ε : ℝ) : C(X,ℝ) :=
  (2:ℝ) • pair (ContinuousMap.id _) a f - pair (ContinuousMap.id _) a a - ε • pair θ F F

theorem point (θ : C(X,X)) (F f a : C(X,ℂ)) (ε : ℝ) (x : X) :
    excess θ F f a ε x =
      2*(star (a x)*f x).re - (star (a x)*a x).re - ε*(star (F (θ x))*F x).re := rfl

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

theorem pair_integral (θ : C(X,X)) (f g : C(X,ℂ)) :
    (∫ x, pair θ f g x ∂μ) = reflect μ θ f g :=
  integral_re (prod_int μ θ f g)

theorem net (θ : C(X,X)) (F f a : C(X,ℂ)) (ε : ℝ) :
    (∫ x, excess θ F f a ε x ∂μ) = score μ f a - ε * reflect μ θ F F := by
  have k (x : C(X,ℝ)) : Integrable x μ :=
    x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [excess,score,WallProjection.pairing,WallProjection.pairing]
  let e := ContinuousMap.id X
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
  have l : Integrable (fun x => 2 * pair e a f x - pair e a a x) μ :=
    ((k (pair e a f)).const_mul 2).sub (k (pair e a a))
  rw [integral_sub l ((k (pair θ F F)).const_mul ε),
    integral_sub ((k (pair e a f)).const_mul 2) (k (pair e a a)),integral_const_mul,
    integral_const_mul,pair_integral,pair_integral,pair_integral]

end

section
variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure (I → G)) [IsProbabilityMeasure μ] {D : C(I → G,ℝ)}
    (hd : ∀ x, 0 < D x) (θ : C(I → G,I → G)) (F f a : C(I → G,ℂ)) (ε : ℝ)

include hd in
theorem sign :
    ε * reflect (tilt μ D) θ F F < score (tilt μ D) f a ↔
      0 < ∫ x, (D * excess θ F f a ε) x ∂μ := by
  have := tilt_prob μ D hd
  rw [← sub_pos,← net (tilt μ D),integral_tilt μ D hd]
  change 0 < _ / (∫ x, D x ∂μ) ↔ _
  rw [lt_div_iff₀ (partition_pos μ D hd),zero_mul]

include hd in
theorem certificate [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {u : ℕ → (I → G)} (r : DenseRange u) :
    ε * reflect (tilt μ D) θ F F < score (tilt μ D) f a ↔
      ∃ c, HaarCertificate.Certifies u (D * excess θ F f a ε) c :=
  (sign μ hd θ F f a ε).trans (HaarCertificate.criterion μ r _)

end
end
end Theory.WallPayoff
