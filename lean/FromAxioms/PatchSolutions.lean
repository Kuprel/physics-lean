import FromAxioms.CosmologicalPatch

/-!
# Explicit spherical solutions and readable patch sizes

A positive homogeneous vacuum component changes the curvature and the
horizon area. At zero additional stress the limiting radius is attained.
At each such horizon the abstract reference heat transfers exhibit every
permitted finite capacity. The transfer model is a separate assumption.
-/
namespace FromAxioms.PatchSolutions
open Matrix Curvature AntiDeSitter Schwarzschild SphericalVacuum GravityActionLinks
open PalatiniVariation CosmologicalPatch AreaCapacity
noncomputable section

section
variable {A : Type*} [CommRing A] [Algebra ℝ A]
  (δ : Fin 4 → Derivation ℝ A A) (r u s c v L : A)
  (hc : Chart 0 r u s c v δ) (hl : ∀ i, δ i L = 0)
include hc hl

theorem radial (i : Fin 4) :
    δ i (1-L*r^2) = if i = 1 then 2*(-L*r) else 0 := by
  simp only [map_sub,Derivation.map_one_eq_zero,Derivation.leibniz,Derivation.leibniz_pow,
    hc.radius,hl,smul_eq_mul]
  split <;> ring

set_option maxHeartbeats 1200000 in
theorem curvature :
    ricci δ (leviCivita δ (metricF (1-L*r^2) r s) (inverseF (1-L*r^2) u v)) =
      (3*L) • metricF (1-L*r^2) r s := by
  have hr := radial δ r u s c v L hc hl
  rw [connection _ _ _ _ _ _ _ _ hc hr]
  have hu := hc.radius_unit
  have hs := hc.sine_unit
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ricci,curvature_apply,Fin.sum_univ_four,symbols,metricF,Derivation.leibniz,
      Derivation.leibniz_pow,hc.radius,hc.reciprocal,hc.cosine,hc.cosecant,hc.sine,
      hl,hr] <;> grind

end

def lapseK (K : ℝ) := 1 - constant (K^2)*R^2

def matter (H K : ℝ) := constant (3*(H^2-K^2)) • metricF (lapseK K) R sine

theorem geometry (H K : ℝ) :
    Stationary frame (leviCivita frame (metricF (lapseK K) R sine)
      (inverseF (lapseK K) U coshFn)) (metricF (lapseK K) R sine)
      (inverseF (lapseK K) U coshFn) vol (3*constant (H^2)) 1 (matter H K) := by
  have hc : Chart 0 R U sine cosine coshFn frame := by
    simpa [constFn,R,U] using ingoing_smooth_chart 0
  have hg := metric_symmetry (lapseK K) R sine
  have hi := SphericalVacuum.inverse (lapseK K) R U sine coshFn hc.radius_unit hc.sine_unit
  have hd := radial frame _ _ _ _ _ (constant (K^2)) hc (fun i => Derivation.map_algebraMap _ _)
  have hh : (matter H K)ᵀ = matter H K := by rw [matter,transpose_smul,hg]
  rw [equation _ _ _ _ _ frame_commuting hg hi (leviCivita_torsion_free _ _ _ hg)
    (leviCivita_compatible _ _ _ hg hi) vol_unit (volume _ _ hd) _ _ _ hh,one_smul]
  have hr := curvature frame _ _ _ _ _ (constant (K^2)) hc (fun i => Derivation.map_algebraMap _ _)
  have h3 (w : ℝ) : 3 * constant w = algebraMap ℝ (SmoothFn 4) (3*w) := by
    rw [map_mul,map_ofNat]
  rw [h3,algebraMap_smul] at hr
  have hv := vacuum_of_ricci frame (leviCivita frame (metricF (lapseK K) R sine)
    (inverseF (lapseK K) U coshFn)) _ _ _ (3*K^2) hg hi hr (by norm_num)
  rw [matter,eq_neg_of_add_eq_zero_left hv,h3,algebraMap_smul,
    constant,algebraMap_smul,mul_sub,sub_smul,sub_eq_add_neg,add_comm]

theorem density (H K : ℝ) :
    source (lapseK K) (matter H K) = constant (3*(K^2-H^2)) * R^2 := by
  have hc := ingoing_smooth_chart 0
  have hi := SphericalVacuum.inverse (lapseK K) R U sine coshFn hc.radius_unit hc.sine_unit
  rw [source,matter,Matrix.mul_smul,inverse_left _ _ hi,trace_smul,trace_one,
    Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Algebra.smul_def]
  change constant (3*(H^2-K^2)) * R^2 - _ = _
  ext x
  have h4 : ((4:SmoothFn 4).val x) = 4 := by
    rw [show (4 : SmoothFn 4) = constFn 4 from (map_ofNat _ 4).symm]
    rfl
  norm_num [constant,h4]
  ring

theorem exists_patch {H K : ℝ} (hp : 0 < H) (hk : H ≤ K) :
    ∃ P : Patch H, P.F = lapseK K ∧ P.T = matter H K ∧ radius P = K⁻¹ := by
  have hK := hp.trans_le hk
  let x : Point := fun _ => Real.log K⁻¹ - 1
  have hR : R.val (ray x 1) = K⁻¹ := by
    simp [R,ray,x,expCoord,Real.exp_neg,Real.exp_log hK]
  have hh : (lapseK K).val (ray x 1) = 0 := by
    change 1 - K^2 * (R.val (ray x 1))^2 = 0
    rw [hR]
    field_simp
    ring
  have hc : Chart 0 R U sine cosine coshFn frame := by
    simpa [constFn,R,U] using ingoing_smooth_chart 0
  have hd := radial frame _ _ _ _ _ (constant (K^2)) hc (fun i => Derivation.map_algebraMap _ _)
  have hi : 0 ≤ (excess (lapseK K) R (constant (H^2))).val x := by
    change 0 ≤ R.val x * (1-(1-K^2*(R.val x)^2)) - H^2*(R.val x)^3
    have hr : 0 < R.val x := Real.exp_pos _
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp.le hk 2))
      (show 0 ≤ (R.val x)^3 by positivity)]
  refine ⟨⟨lapseK K,-constant (K^2)*R,matter H K,?_,x,1,zero_le_one,hd,
    geometry H K,hi,?_,hh⟩,rfl,rfl,hR⟩
  · rw [matter,transpose_smul,metric_symmetry]
  · intro t _
    rw [density]
    change 0 ≤ 3*(K^2-H^2) * (R.val (ray x t))^2
    exact mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (pow_le_pow_left₀ hp.le hk 2))) (sq_nonneg _)

theorem exact_capacity {G h H : ℝ} (hg : 0 < G) (hh : 0 < h) (hp : 0 < H)
    {n : ℕ} (hn : 0 < n) :
    readable G h H n ↔ Real.log n ≤ Real.pi / (G * h * H^2) := by
  refine ⟨horizon_limit _ _ _ hg hh hp n hn,?_⟩
  intro hfit
  obtain ⟨P,_,_,hr⟩ := exists_patch hp le_rfl
  have ht : (n : ℝ) ≤ Real.exp (4 * Real.pi * radius P ^ 2 / (4 * (G*h))) := by
    apply (Real.log_le_iff_le_exp (by positivity : 0 < (n:ℝ))).mp
    apply hfit.trans_eq
    rw [hr]
    field_simp
  obtain ⟨D,hc,hl,hd⟩ := sharp_capacity hg hh n hn ht
  exact ⟨P,D,Or.inr ⟨hc,hl⟩,hd.1⟩

end
end FromAxioms.PatchSolutions
