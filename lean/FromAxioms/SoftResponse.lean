import FromAxioms.DiracResponse
import FromAxioms.RadiativeModes

/-!
# Low-energy photon emission from the Dirac equation

The first variation of the Dirac field at a shifted momentum has a
simple pole as the photon frequency goes to zero. Extract its residue
from any differentiable first-order solution. Compare it with the
variation of the scalar action for the same Maxwell wave.
-/

namespace FromAxioms.SoftResponse
noncomputable section
open Matrix Forces QEDScattering DiracResponse ComptonResponse
open Soft (slash gam dot)
open Filter Topology

variable {m e : ℝ} {p q a : Four} {u : Spinor}

theorem numerator (hu : dirac m p *ᵥ u = 0) (q a : Four) :
    (slash gam (p+q) + (Complex.I * m) • (1 : SpinMatrix)) *ᵥ (slash gam a *ᵥ u) =
      (2 * dot p a) • u + slash gam q *ᵥ (slash gam a *ᵥ u) := by
  rw [dirac, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu
  have h := congrArg (fun M : SpinMatrix => M *ᵥ u)
    (Soft.slash_anticomm gam Soft.gam_clifford p a)
  simp only [add_mulVec, ← mulVec_mulVec, hu, mulVec_smul, smul_mulVec, one_mulVec] at h
  rw [QED.slash_add, add_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← h]
  abel

theorem response {ψ : DiracResponse.Path} (h : FirstOrder m p q q (e • a) 0 u ψ)
    (hu : dirac m p *ᵥ u = 0) (hp : dot p p = -m^2) (hq : dot q q = 0)
    (hn : dot p q ≠ 0) :
    velocity ψ (p+q) = (e * (dot p a / dot p q)) • u +
      (e / (2 * dot p q)) • (slash gam q *ᵥ (slash gam a *ᵥ u)) := by
  have hs := (compton_poles m p q q hp hq hq).1
  have hoff : dot (p+q) (p+q) + m^2 ≠ 0 := by rw [hs]; exact mul_ne_zero two_ne_zero hn
  rw [h.determined _ hoff, fixed (solves m) _ hoff, interaction, perturb_zero, add_zero]
  have he : perturb m q (e • a) (incoming p u) (p+q) =
      e • (slash gam a *ᵥ u) := by
    change DiracModes.insertion m (p+q-q) (e • a) *ᵥ incoming p u (p+q-q) = _
    rw [add_sub_cancel_right, DiracModes.charge_vertex, incoming, if_pos rfl, smul_mulVec]
  rw [he, electron, hs, mulVec_smul, smul_mulVec, numerator hu, smul_add, smul_add]
  congr 1
  · rw [smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [smul_smul, div_eq_mul_inv]

theorem scaled (p q : Four) (t : ℝ) : dot p (t • q) = t * dot p q := by
  rw [dot_minkowski, dot_minkowski, map_smul, smul_eq_mul]

theorem null_scaled (hq : dot q q = 0) (t : ℝ) : dot (t • q) (t • q) = 0 := by
  rw [scaled, dot_minkowski, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← dot_minkowski, hq, mul_zero, mul_zero]

def Family (m e : ℝ) (p q a : Four) (u : Spinor) (Ψ : ℝ → DiracResponse.Path) :=
  ∀ t : ℝ, t ≠ 0 → FirstOrder m p (t • q) (t • q) (e • a) 0 u (Ψ t)

theorem family (hu : dirac m p *ᵥ u = 0) (hp : dot p p = -m^2)
    (hq : dot q q = 0) (hn : dot p q ≠ 0) (e : ℝ) (a : Four) :
    ∃ Ψ, Family m e p q a u Ψ := by
  refine ⟨fun t => trial m p (t • q) (t • q) (e • a) 0 u, ?_⟩
  intro t ht
  obtain ⟨hs,ht'⟩ := compton_poles m p (t • q) (t • q) hp (null_scaled hq t) (null_scaled hq t)
  have hne : 2 * dot p (t • q) ≠ 0 := by
    rw [scaled]; exact mul_ne_zero two_ne_zero (mul_ne_zero ht hn)
  exact exists_solution hu (hs.trans_ne hne) (ht'.trans_ne (neg_ne_zero.mpr hne)) _ _

theorem residue {Ψ : ℝ → DiracResponse.Path} (h : Family m e p q a u Ψ)
    (hu : dirac m p *ᵥ u = 0) (hp : dot p p = -m^2) (hq : dot q q = 0)
    (hn : dot p q ≠ 0) :
    Tendsto (fun t : ℝ => t • velocity (Ψ t) (p + t • q))
      (𝓝[≠] 0) (𝓝 ((e * (dot p a / dot p q)) • u)) := by
  let L := (e * (dot p a / dot p q)) • u
  let R := (e / (2 * dot p q)) • (slash gam q *ᵥ (slash gam a *ᵥ u))
  have hc : Continuous (fun t : ℝ => L + t • R) := by fun_prop
  have hl : Tendsto (fun t : ℝ => L + t • R) (𝓝[≠] 0) (𝓝 L) := by
    simpa using! (hc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [response (h t ht) hu hp (null_scaled hq t) (by rw [scaled]; exact mul_ne_zero ht hn),
    scaled, Soft.slash_smul, smul_mulVec, smul_add]
  congr 1
  · unfold L
    rw [smul_smul]
    congr 1
    field_simp
  · unfold R
    rw [smul_smul (e / _ : ℝ) t]
    congr 2
    field_simp

/-- One physical Maxwell wave fixes both soft factors. The scalar
coefficient is evaluated by differentiating the minimally coupled action
and inverting the free kinetic operator at the shifted momentum. -/
theorem same_factor (hu : dirac m p *ᵥ u = 0) (hp : dot p p = -m^2)
    (hw : candidate1 1 (-1) q a = 0) (ha : ¬ ∃ s : ℝ, a = s • q)
    (hn : dot p q ≠ 0) (e : ℝ) :
    let scalar := deriv (TreeResponse.coupled minkowski e m p (p+q) a) 0 *
      (minkowski (p+q) (p+q) + m^2)⁻¹
    (∃ Ψ, Family m e p q a u Ψ) ∧
      ∀ Ψ, Family m e p q a u Ψ →
        Tendsto (fun t : ℝ => t • velocity (Ψ t) (p + t • q)) (𝓝[≠] 0) (𝓝 (scalar • u)) := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp [dot_minkowski] at hn
  have hnull : dot q q = 0 := by
    rw [dot_minkowski]
    exact (RadiativeModes.photon q a hq hw ha).1
  refine ⟨family hu hp hnull hn e a, ?_⟩
  intro Ψ h
  have hoff : minkowski (p+q) (p+q) + m^2 ≠ 0 := by
    rw [← dot_minkowski, (compton_poles m p q q hp hnull hnull).1]
    exact mul_ne_zero two_ne_zero hn
  have he := RadiativeModes.electromagnetic hq hw ha p m e
    ((dot_minkowski p p).symm.trans hp) hoff (mul_inv_cancel₀ hoff)
  rw [he, ← dot_minkowski, ← dot_minkowski]
  exact residue h hu hp hnull hn

end
end FromAxioms.SoftResponse
