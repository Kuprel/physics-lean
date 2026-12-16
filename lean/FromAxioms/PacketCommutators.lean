import FromAxioms.PacketOperators

/-!
# Kinetic commutators on Schwartz functions

The two derivatives hitting a product give two copies of its first
derivative. They cancel the factor of two in the kinetic energy.
-/
namespace FromAxioms.PacketCommutators
noncomputable section
open ForceVariance MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ComplexConjugate SchwartzMap RealInnerProductSpace ContDiff

open PacketOperators FourierTransform

theorem mixed (u v : Space) (φ : Packet) :
    ∂_{u} (∂_{v} φ) = ∂_{v} (∂_{u} φ) := by
  have h : 𝓕 (∂_{u} (∂_{v} φ)) = 𝓕 (∂_{v} (∂_{u} φ)) := by
    ext x : 1
    have hp (w : Space) : Function.HasTemperateGrowth (fun x => inner ℝ x w) := by fun_prop
    simp only [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hp u), SchwartzMap.smulLeftCLM_apply_apply (hp v)]
    simp
    ring
  simpa only [fourierInv_fourier_eq] using congrArg (fun f : Packet => 𝓕⁻ f) h

theorem dx (i j : Fin 3) (f : Packet) :
    ∂_{e i} (X j f) = X j (∂_{e i} f) + if i = j then f else 0 := by
  let c : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hv : (⇑(X j f)) = ⇑c * ⇑f := funext (X_apply j f)
  ext x : 1
  have h := c.hasFDerivAt.mul ((f.differentiable x).hasFDerivAt)
  rw [lineDerivOp_apply_eq_fderiv, hv, h.fderiv]
  simp only [add_apply, X_apply, lineDerivOp_apply_eq_fderiv]
  by_cases hij : i = j <;> simp [c, e, hij]

theorem lap_X (j : Fin 3) (f : Packet) : Δ (X j f) = X j (Δ f) + (2 : ℂ) • ∂_{e j} f := by
  rw [SchwartzMap.laplacian_eq_sum e, SchwartzMap.laplacian_eq_sum e]
  ext x : 1
  fin_cases j <;>
    simp [Fin.sum_univ_three, dx, lineDerivOp_add, X_apply] <;> ring

theorem lap_d (j : Fin 3) (f : Packet) : Δ (∂_{e j} f) = ∂_{e j} (Δ f) := by
  rw [SchwartzMap.laplacian_eq_sum e, SchwartzMap.laplacian_eq_sum e]
  have h (i : Fin 3) : ∂_{e i} (∂_{e i} (∂_{e j} f)) = ∂_{e j} (∂_{e i} (∂_{e i} f)) := by
    rw [mixed (e i) (e j) f, mixed (e i) (e j)]
  simp only [Fin.sum_univ_three, h, lineDerivOp_add]

theorem KP (m : ℝ) (j : Fin 3) (f : Packet) :
    kinetic m (P j f) = P j (kinetic m f) := by
  have hs (c : ℂ) (ψ : Packet) : Δ (c • ψ) = c • Δ ψ := by
    rw [← SchwartzMap.laplacianCLM_eq ℂ, map_smul, SchwartzMap.laplacianCLM_eq]
  rw [kinetic, P, hs, lap_d, P, kinetic, lineDerivOp_smul, smul_comm]

theorem KX (m : ℝ) (j : Fin 3) (f : Packet) :
    kinetic m (X j f) = X j (kinetic m f) - (Complex.I / (m : ℂ)) • P j f := by
  ext x : 1
  simp only [kinetic, lap_X, smul_apply, add_apply, sub_apply, X_apply, P_apply, smul_eq_mul]
  rw [div_eq_mul_inv, mul_inv]
  linear_combination -(m : ℂ)⁻¹ * (∂_{e j} f) x * Complex.I_sq

end
end FromAxioms.PacketCommutators
