import checks.CheckWardSmoothed
import checks.CheckTraceMassState
import math.WardRadialBalance

/-!
# Spatial sampling in the selected vacuum

A difference of two tests recovers the symmetric part of the spatial
kernel. The formula uses no symmetry of the field under rotation.
-/
namespace WilsonPublicCheck.Stress
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

namespace Insertion
open TraceHeat PointSpectrum
open Trace (valid halfStep complexify complexify_eq probe_translate half_square sampleState sampling
  attenuation att_smooth split_sample diagonal_difference real_bounded real_pair test_eq)
variable (U : Insertion T)

theorem origin (h : T.Reconstructed) (P : Phases T) {r : ℝ} (a : 0 ≤ r) (i : ℕ) :
    (∫ p, attenuation r p ∂T.theory.energyMomentum.diagonal (U.vectors i)) =
    TraceHeat.reading (U.pairKernel P) (probe 0 i) (1+r) := by
  rw [U.smeared h P _ (by positivity)]
  simpa only [vectors,one_mul] using att_smooth h (U.state (complexify (probe 0 i))) r (fun _ => 1)

theorem difference (h : T.Reconstructed) (P : Phases T)
    {r : ℝ} (a : 0 ≤ r) (i : ℕ) (z : Spacetime) :
    2 * TraceHeat.reading (U.pairKernel P) (probe 0 i) (1+r) -
      2 * sampleState T (U.vectors i) r z =
    TraceHeat.reading (U.pairKernel P) (probe 0 i - probe z i) (1+r) := by
  rw [← U.origin h P a,sampleState,← split_sample _ a,
    U.smeared h P _ (by positivity),U.sub,← U.translate h P z i,diagonal_difference h,factor_average]
  exact att_smooth h (U.state (complexify (probe 0 i))) r (factor z)

theorem point_sample (h : T.Reconstructed) (P : Phases T)
    {v : T.H.carrier} (w : Tendsto U.vectors atTop (𝓝 v))
    {r : ℝ} (a : 0 ≤ r) (z : Spacetime) :
    2 * U.pairKernel P (1+r) (0,0) - 2 * sampleState T v r z =
    U.pairKernel P (1+r) (0,0) - U.pairKernel P (1+r) (0,z) -
      U.pairKernel P (1+r) (z,0) + U.pairKernel P (1+r) (z,z) := by
  have k := U.bounded h P (show 0 < 1+r by positivity)
  have u := sharp k 0 0
  have l := (u.const_mul 2).sub ((((sampling T a z).tendsto v).comp w).const_mul 2)
  have q := ((u.sub (sharp k 0 z)).sub (sharp k z 0)).add (sharp k z z)
  refine tendsto_nhds_unique l (q.congr fun i => ?_)
  exact (k.diff (probe 0 i) (probe z i)).symm.trans (U.difference h P a i z).symm

open Sparse

theorem centered_kernel (h : T.Reconstructed) (P : Phases T)
    {r : ℝ} (a : 0 < r) (z : Spacetime) :
    U.pairKernel P r (z,z) = U.pairKernel P r (0,0) := by
  obtain ⟨v,e⟩ := h.represents (⟨4,U.val⟩ : T.Tag)
  have eq : U.labels = Sparse.fields T (fun _ : Fin 2 => v) := funext fun _ =>
    (congrArg (fun z : T.Tag => T.toLabel z.1 z.2) e).symm
  have u := Trace.same_ray P T.selected (fun _ : Fin 2 => v) _ 0 z Trace.steps a 0
  have f (y : Spacetime) : Trace.points (y,y) = offset 2 y := by
    apply Trace.unpack.injective
    rfl
  have k : offset 2 (0:Spacetime) = 0 := by
    apply Trace.unpack.injective
    rfl
  simp only [add_zero,zero_add] at u
  rw [pairKernel,Trace.realKernel,Trace.realKernel,wave,wave,eq,f,f,k]
  exact u

theorem physical (h : T.Reconstructed) (P : Phases T) {v : T.H.carrier}
    (w : Tendsto U.vectors atTop (𝓝 v)) {r : ℝ} (a : 0 < r) (x : Space) :
    2*WardRadial.read (Trace.jointData h v) r x =
    U.pairKernel P (1+r) (0,site x 0) + U.pairKernel P (1+r) (site x 0,0) := by
  have j := U.point_sample h P w a.le (site x 0)
  rw [U.centered_kernel h P (by positivity) (site x 0)] at j
  have e : WardRadial.read (Trace.jointData h v) r x = sampleState T v r (site x 0) := by
    rw [WardRadial.read_eq,sampleState]
    apply integral_congr_ae
    filter_upwards [cone_ae h v] with p hp
    change Real.exp (-r*time p)*Real.cos ⟪spatial p,x⟫_ℝ = _
    rw [Trace.oscillation,Trace.site_inner,attenuation,
      max_eq_right ((norm_nonneg (spatial p)).trans hp),mul_comm]
  rw [e]
  linarith only [j]

end Insertion

end
end WilsonPublicCheck.Stress

#print axioms WilsonPublicCheck.Stress.Insertion.origin
#print axioms WilsonPublicCheck.Stress.Insertion.difference
#print axioms WilsonPublicCheck.Stress.Insertion.point_sample
#print axioms WilsonPublicCheck.Stress.Insertion.centered_kernel
#print axioms WilsonPublicCheck.Stress.Insertion.physical
