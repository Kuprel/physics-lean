import FromAxioms.ResetPrincipal

/-!
# Checking the stress directly in the affine coordinate

Take the two derivatives after transforming each leg of the
subtracted kernel back to the original coordinate. Derivatives of the
half-densities multiply the vanishing diagonal imaginary part.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def affineOdd (R : ℝ) (K r : ℝ → ℝ) (c b s t : ℝ) :=
  let y := chart R (s+t/2)
  let z := chart R (s-t/2)
  (changeKernel K r c b y z).im / √(J R y * J R z)

def split (R : ℝ) (F : ℝ → ℝ) (s t : ℝ) :=
  let y := chart R (s+t/2)
  let z := chart R (s-t/2)
  ((F y * pulse z - pulse y * F z) / mass) / √(J R y * J R z)

theorem split_deriv {F : ℝ → ℝ} {D R s : ℝ}
    (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) (ha : HasDerivAt F D (chart R s)) :
    HasDerivAt (split R F s)
      ((D * pulse (chart R s) - rate (chart R s) * F (chart R s)) / mass /
      J R (chart R s)^2) 0 := by
  let v := chart R s
  let y := fun t : ℝ => chart R (s+t/2)
  let z := fun t : ℝ => chart R (s-t/2)
  have hy : y 0 = v := by simp [y,v]
  have hz : z 0 = v := by simp [z,v]
  have hj := positive hr v
  have hi := (hasDerivAt_id' (0:ℝ)).div_const 2
  have hp : HasDerivAt y ((J R v)⁻¹*(1/2)) 0 := by
    have h : HasDerivAt (chart R) (J R v)⁻¹ (s+0/2) := by simpa using chart_rate hr hs
    exact h.comp 0 (hi.const_add s)
  have hm : HasDerivAt z ((J R v)⁻¹*(-(1/2))) 0 := by
    have h : HasDerivAt (chart R) (J R v)⁻¹ (s-0/2) := by simpa using chart_rate hr hs
    exact h.comp 0 (hi.const_sub s)
  have hap := (show HasDerivAt F D (y 0) by rwa [hy]).comp 0 hp
  have ham := (show HasDerivAt F D (z 0) by rwa [hz]).comp 0 hm
  have hfp := (show HasDerivAt pulse (rate v) (y 0) by rw [hy]; exact pulse_rate v).comp 0 hp
  have hfm := (show HasDerivAt pulse (rate v) (z 0) by rw [hz]; exact pulse_rate v).comp 0 hm
  have hnum := (((hap.fun_mul hfm).fun_sub (hfp.fun_mul ham)).div_const mass)
  have hd : Differentiable ℝ (J R) := by unfold J; fun_prop
  have hden := (((hd (y 0)).hasDerivAt.comp 0 hp).fun_mul
    ((hd (z 0)).hasDerivAt.comp 0 hm)).sqrt (by
      dsimp only [Function.comp_apply]
      rw [hy,hz]
      positivity)
  have hsqrt : √(J R (y 0) * J R (z 0)) = J R v := by
    rw [hy,hz,← sq,Real.sqrt_sq hj.le]
  have hratio := hnum.div hden (by
    dsimp only [Function.comp_apply]
    rw [hsqrt]
    exact hj.ne')
  unfold split
  apply hratio.congr_deriv
  dsimp only [Function.comp_apply]
  rw [hsqrt,hy,hz]
  change _ = (D * pulse v - rate v * F v) / mass / J R v^2
  have hn := mass_pos
  field_simp
  ring


theorem rescale {K : ℝ → ℝ} (hk : Continuous K) (r : ℝ → ℝ)
    (c b : ℝ) {R s : ℝ} (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (affineOdd R K r c b s)
      (stress K r c b (chart R s) / J R (chart R s)^2) 0 := by
  rw [stress,(differentiated hk r c b (chart_maps hr hs)).deriv]
  have he : affineOdd R K r c b s = split R (smear K pulse) s := by
    funext t
    simp only [split,affineOdd,odd_part]
  rw [he]
  exact split_deriv hr hs (smear_deriv hk (chart_maps hr hs))

theorem principal_affine {R s : ℝ} (hr : 0 < R) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (split R (principal (pv R) pulse) s) (flux R (chart R s) / J R (chart R s)^2) 0 := by
  have h := split_deriv hr hs (principal_deriv R (chart_maps hr hs))
  rwa [principal_flux R (chart_maps hr hs)] at h


end
end FromAxioms.LocalReset
