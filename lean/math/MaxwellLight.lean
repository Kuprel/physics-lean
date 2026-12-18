import math.MaxwellRainich
import math.MaxwellSlab

/-!
# Exact electromagnetic energy across a null cut

A right-moving cut sees just two transverse combinations. The outward
flux bound is sharp precisely when both combinations vanish everywhere
on the ray. The same sum of squares controls transverse tidal focusing.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded MaxwellPotential Poynting LightSheets Horizon Real Set

def transverse (E B : Field) (x : Event) : ℝ :=
  (E 1 x - B 2 x)^2 + (E 2 x + B 1 x)^2

variable (E B : Field) (x : Event)

theorem transverse_stress : quad (tensor E B x) ray = transverse E B x := by
  rw [tensor_matrix]
  simp [LightSheets.ray,Horizon.quad_vec,stress,flow,energy,Fin.sum_univ_three,transverse]
  ring

theorem transverse_zero :
    transverse E B x = 0 ↔ E 1 x = B 2 x ∧ E 2 x = -B 1 x := by
  unfold transverse
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (E 1 x - B 2 x),sq_nonneg (E 2 x + B 1 x)]
  · rintro ⟨a,b⟩
    simp [a,b]

theorem transverse_nonneg : 0 ≤ transverse E B x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem transverse_trace {R : LightSheets.Tensor} (h : RiemannSymmetries R) (G f : ℝ)
    (hE : contraction R - (8 * π * G) • tensor E B x = f • eta) :
    (tidal R).trace = 8 * π * G * transverse E B x :=
  (null_einstein h _ G f hE).trans (by rw [transverse_stress])

theorem light_convergence {R : Form} {κ f : ℝ} (hκ : 0 ≤ κ)
    (hf : R - κ • tensor E B x = f • eta)
    {k : Fin 4 → ℝ} (hk : IsLightRay k) :
    0 ≤ quad R k := by
  rw [light_ray_relation _ _ _ _ hf k hk]
  exact mul_nonneg hκ (null_energy E B x hk)

variable {E B} {j : Field} {ρ : Scalar} (w : Space) {L : ℝ}

theorem cut_value :
    NullSlabFlux.cut (NullStress.nullFlux (slab E B w)) L =
      ∫ r in (0:ℝ)..L, transverse E B (line w (r,r)) := by
  simp only [NullSlabFlux.cut,NullStress.nullFlux,slab,Function.comp_apply,transverse_stress]

theorem outgoing_bound (h : MaxwellLaws E B j ρ) (hL : 0 ≤ L) :
    NullStress.outgoing (slab E B w) (sideEnergy E B j w) (sideForce E B j ρ w) L ≤
      NullSlabFlux.initial (energy 1 1 E B ∘ line w) L -
      NullSlabFlux.initial (flow 1 E B 0 ∘ line w) L := by
  rw [← sub_nonneg,← null_cut w h hL,cut_value]
  exact intervalIntegral.integral_nonneg_of_forall hL fun _ => transverse_nonneg _ _ _

theorem cut_zero_iff (he : Regular E) (hb : Regular B) (hL : 0 < L) :
    NullSlabFlux.cut (NullStress.nullFlux (slab E B w)) L = 0 ↔
      ∀ r ∈ Icc (0:ℝ) L, let p := line w (r,r)
        E 1 p = B 2 p ∧ E 2 p = - B 1 p := by
  rw [cut_value]
  have hc : Continuous (fun r : ℝ => transverse E B (line w (r,r))) := by
    have ct : Continuous (transverse E B) :=
      (((he 1).continuous.sub (hb 2).continuous).pow 2).add
        (((he 2).continuous.add (hb 1).continuous).pow 2)
    exact ct.comp ((line_continuous w).comp (continuous_id.prodMk continuous_id))
  constructor
  · intro hz r hr
    apply (transverse_zero E B _).mp
    by_contra hn
    have hp := lt_of_le_of_ne (transverse_nonneg _ _ _) (Ne.symm hn)
    exact (intervalIntegral.integral_pos hL hc.continuousOn
      (fun _ _ => transverse_nonneg _ _ _) ⟨r,hr,hp⟩).ne hz.symm
  · intro h
    calc
      _ = ∫ _r in (0:ℝ)..L, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hL.le]
        exact fun r hr => (transverse_zero _ _ _).mpr (h r hr)
      _ = 0 := by simp

theorem outgoing_eq_iff (h : MaxwellLaws E B j ρ) (hL : 0 < L) :
    NullStress.outgoing (slab E B w) (sideEnergy E B j w) (sideForce E B j ρ w) L =
      NullSlabFlux.initial (energy 1 1 E B ∘ line w) L -
      NullSlabFlux.initial (flow 1 E B 0 ∘ line w) L ↔
      ∀ r ∈ Icc (0:ℝ) L, let p := line w (r,r)
        E 1 p = B 2 p ∧ E 2 p = - B 1 p := by
  rw [← cut_zero_iff w h.e h.b hL,null_cut w h hL.le,sub_eq_zero,eq_comm]

end
end Theory.Electrodynamics
