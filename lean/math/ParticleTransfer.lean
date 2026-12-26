import math.LittleCyclic

/-!
# Changing internal coordinates in an induced particle

A unitary map intertwining the two stabilizer actions acts on a
wavefunction at each momentum. This identifies the full Poincaré
representations including all translations.
-/

namespace Theory.ParticleTransfer
open MeasureTheory Filter SpinFrame SpinPoincare Wigner FrameChange
open HaarOrbit SharpMass LittleCyclic SpinWave
noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def Equivalent (U : SharpMass.Action H) (W : SharpMass.Action K) :=
  ∃ T : H ≃ₗᵢ[ℂ] K, ∀ g x, T (U g x) = W g (T x)

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : H ≃ₗᵢ[ℂ] K)

def apply : Lp H 2 μ →ₗ[ℂ] Lp K 2 μ :=
  T.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 2 μ

theorem ae (f : Lp H 2 μ) : ⇑(apply μ T f) =ᵐ[μ] fun p => T (f p) :=
  T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp f

theorem inverse (f : Lp H 2 μ) : apply μ T.symm (apply μ T f) = f := by
  apply Lp.ext
  filter_upwards [ae μ T.symm (apply μ T f),ae μ T f] with p a b
  rw [a,b,T.symm_apply_apply]

def lift : Lp H 2 μ ≃ₗᵢ[ℂ] Lp K 2 μ where
  toLinearMap := apply μ T
  invFun := apply μ T.symm
  left_inv := inverse μ T
  right_inv := inverse μ T.symm
  norm_map' f := by
    change ‖apply μ T f‖ = ‖f‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f)
      ((ae μ T f).mono fun p hp => by rw [hp,T.norm_map])

end

variable {U : SharpMass.Action H} {m : ℝ} {p : Shell m} {L : Section p}
    {μ : Measure (Shell m)}

theorem transfer (R : Realization U L μ)
    (inv : ∀ g : Spinor, MeasurePreserving (fun q => g • q) μ μ)
    (D : Little p →* Module.End ℂ K) (W : MomentumSpectrum.Rep μ K)
    (law : ∀ g f, ∀ᵐ q ∂μ, W g f q =
      phase g.shift q • D (residual L q g.linear) (f (g.linear⁻¹ • q)))
    (T : R.F ≃ₗᵢ[ℂ] K) (e : ∀ a x, T (R.D a x) = D a (T x)) :
    Equivalent U W := by
  refine ⟨R.T.trans (lift μ T),fun g x => ?_⟩
  change apply μ T (R.T (U g x)) = W g (apply μ T (R.T x))
  apply Lp.ext
  filter_upwards [ae μ T (R.T (U g x)),R.action g x,law g (apply μ T (R.T x)),
    (inv g.linear⁻¹).quasiMeasurePreserving.ae (ae μ T (R.T x))] with q a b c d
  rw [a,b,c,d,map_smul,e]

theorem by_model (R : Realization U L μ) (M : SpinIrrep.Model L μ K)
    (T : R.F ≃ₗᵢ[ℂ] K) (e : ∀ a x, T (R.D a x) = M.D a (T x)) :
    Equivalent U M.U := by
  refine transfer R M.inv M.D M.U ?_ T e
  intro g f
  have eq : M.U g f = M.U (MomentumSpectrum.translate g.shift)
      (M.U (Imprimitivity.frame g.linear) f) := by
    nth_rw 1 [← Imprimitivity.factor g]
    rw [map_mul]
    rfl
  rw [eq]
  filter_upwards [M.law g.shift (M.U (Imprimitivity.frame g.linear) f),
    M.frame g.linear f] with p a b
  rw [a]
  exact congrArg (phase g.shift p • ·) b
end
end Theory.ParticleTransfer
