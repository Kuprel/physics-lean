import FromAxioms.AdSGravity
import FromAxioms.FlatLightSheet
import FromAxioms.ModularSpectrum
import FromAxioms.PhysicalConsequences

/-!
# Geometry, modular spectra and spacelike tests

These constructions specify where the extra geometric or operational
information enters. They never identify an arbitrary smooth metric with
a solution of the gravitational equations.
-/
namespace FromAxioms.HorizonCalibration
noncomputable section
open Set Filter Topology SourceNode

section AdS
open AdSGravity
variable {A : Type*} [CommRing A] [Algebra ℝ A] (r u : A)
  (δ : Fin 3 → Derivation ℝ A A) (L : ℝ)

/-- Oppositely moving profiles, including all constants, solve the
vacuum equation in the three-dimensional Bondi chart. -/
theorem chiral_vacuum (H : Chart r u δ) (hL : 0 < L) (f g : A)
    (rf : δ 1 f = 0) (rg : δ 1 g = 0)
    (hf : δ 0 f = δ 2 f) (hg : δ 0 g = -δ 2 g) :
    -1 / L^2 < 0 ∧ Vacuum r u (f+g) (f-g) δ L := by
  refine ⟨div_neg_of_neg_of_pos (by norm_num) (by positivity),
    (vacuum_iff_conserved _ _ _ _ _ _ H hL.ne' (by simp [rf,rg]) (by simp [rf,rg])).mpr ?_⟩
  simp [Conserved,hf,hg,sub_eq_add_neg]

end AdS

section Generator
open Matrix Curvature RayTransport Rays RayBundle MetricLightSheets

/-- Every starting point, every nonzero light direction and every
nonnegative finite length admit a straight generator in the flat chart. -/
def straight (p k : Pt) (null : Horizon.IsLightRay k) (ne : k ≠ 0)
    (L : ℝ) (pos : 0 ≤ L) : Arc where
  g := flat
  q := flat
  symmetric := (FlatLightSheet.arc 0 le_rfl).symmetric
  inverse := flat_mul_flat
  x := fun t => p + t • k
  v := fun _ => k
  length := L
  generator := by
    refine ⟨pos,fun t _ => ?_,fun t _ => ?_⟩
    · simpa using ((hasDerivAt_id' t).smul_const k).const_add p
    · have hz : connection (LC flat flat) (p + t • k) k = 0 := by
        rw [FlatLightSheet.flat_connection]
        ext i j
        simp [connection,atPoint]
      rw [hz,zero_mulVec,neg_zero]
      exact hasDerivAt_const _ _
  chart := by
    have ref := (FlatLightSheet.arc 0 le_rfl).chart
    change atPoint flat _ = _ at ref
    rw [← ref]
    ext i j
    simp [atPoint,flat_apply]
  light := null
  nonzero := ne

end Generator

section Horizon
open PremiseLinks Unruh

/-- The scaled near-horizon correlator has a least positive imaginary
Killing-time period. Existence of that state is a separate question. -/
theorem period {c a κ : ℝ} {W : ℂ → ℂ} (hc : 0 < c) (ha : 0 < a) (hk : 0 < κ)
    (state : EmptyToFallers c a κ W) :
    IsLeast {b : ℝ | 0 < b ∧ ∀ t : ℝ, t ≠ 0 → W (t + b * Complex.I) = W t}
      (2 * Real.pi * c / κ) := by
  have eq (t : ℂ) : W t = ((a^2/κ^2:ℝ):ℂ) * vacuumOnWorldline c κ t :=
    (state t).trans (rescale c a κ ha.ne' hk.ne' t)
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · intro t _
    rw [eq,eq (t:ℂ),vacuumOnWorldline_periodic c κ hc.ne' hk.ne']
  · rintro b ⟨hb,rep⟩
    by_contra! lt
    have h := rep 1 one_ne_zero
    rw [eq,eq (↑(1:ℝ) : ℂ)] at h
    exact (vacuumOnWorldline_no_smaller_period c κ b hc hk hb lt 1 one_ne_zero).2.2
      (mul_left_cancel₀ (by exact_mod_cast (by positivity : (a^2 / κ^2 : ℝ) ≠ 0)) h)

end Horizon

section Modular
open ModularSpectrum

/-- Any nonzero central charge in this modular spectrum requires an
infinite state index. A22 also allows finite spectra. -/
theorem infinite {ι : Type*} {c : ℝ} (S : Spectrum ι c) : Infinite ι := by
  classical
  refine ⟨fun finite => ?_⟩
  let _ := Fintype.ofFinite ι
  have cont : Continuous (fun b => partition S.p S.q b b) := by
    simp only [partition,tsum_fintype,weight]
    fun_prop
  have small := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply not_tendsto_atTop_of_tendsto_nhds small
  have h : Tendsto dual (𝓝[>] (0:ℝ)) atTop := by
    unfold dual
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  have big := Real.tendsto_exp_atTop.comp
    ((h.atTop_add_atTop h).atTop_mul_const (show 0 < c / 24 by have := S.positive; positivity))
  refine tendsto_atTop_mono' _ ?_ big
  filter_upwards [self_mem_nhdsWithin] with b hb
  have pos : 0 < b := hb
  have hd : 0 < dual b := by unfold dual; positivity
  rw [S.modular b b pos pos]
  simpa [Function.comp_def,mul_div_assoc] using S.vacuum hd hd

end Modular

section Spacelike
open PremiseLinks
variable {F L E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped NNReal

/-- The only link needed between the probability and propagation
experiments is that a controllable change in a remote expectation
would be recorded among the controlled influences. The bound uses
the same speed and frame for every operation and readout. -/
theorem commute (dt : F → L → ℝ) (dist : F → L → ℝ≥0)
    (a20 : A20 dt) (a21 : A21 dt dist) :
    ∃ c : ℝ, 0 < c ∧ ∀ (i : F) (t r : ℝ), c * t < r →
      ∀ (U : E ≃ₗ[ℂ] E) (P : E →ₗ[ℂ] E),
      (∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) →
      (∀ ψ, inner ℂ (U ψ) (P (U ψ)) ≠ inner ℂ ψ (P ψ) →
        ∃ l, dt i l ≤ t ∧ r ≤ (dist i l : ℝ)) →
      NoSignal U P ∧ P ∘ₗ U.toLinearMap = U.toLinearMap ∘ₗ P := by
  obtain ⟨c,hc,cone⟩ := PhysicalConsequences.forward_cone dt dist a20 a21
  refine ⟨c,hc,?_⟩
  intro i t r sep U P unitary link
  have no : NoSignal U P := by
    intro ψ
    by_contra h
    obtain ⟨l,ht,hr⟩ := link ψ h
    exact sep.not_ge (hr.trans ((cone i l).trans (mul_le_mul_of_nonneg_left ht hc.le)))
  exact ⟨no,commute_of_noSignal U P unitary no⟩

end Spacelike
end
end FromAxioms.HorizonCalibration
