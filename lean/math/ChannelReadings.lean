import math.ScatteringSources

/-!
# Identifying a long-range source and testing a deflection

Screen readings need only approach some weighted sum of the couplings at
each fixed separation. A single transverse change of polarization description measures
the mismatch in a collision. The remaining comparisons are consequences.
-/
namespace Theory
noncomputable section
open StaticExperiments PhysicalConsequences PhysicalInputs Forces QEDScattering
  Filter Set Topology Matrix

variable {P S ι : Type*} {T : StaticTest P S} {g : ι → ℝ} {meet : ι → ι → Prop}

namespace ChannelReadings

/-- The two coordinate descriptions differ in one transverse direction. -/
def transverse : Four := ![0,0,1,0]

theorem transverse_allowed : minkowski transverse qUp = 0 := by
  simp [transverse,qUp,minkowski_vec]

def factor (a b E F k θ : ℝ) (ε : Four → Four → ℝ) :=
  soft2 minkowski ![-1,-1,1,1] ![a,b,a,b]
    ![pA E k,pB F k,pA' E k θ,pB' F k θ] qUp ε

theorem difference {E F : ℝ} (he : 0 < E) (hf : 0 < F)
    (a b k θ : ℝ) (ε : Four → Four → ℝ) :
    factor a b E F k θ (shift2 minkowski qUp transverse ε) =
      factor a b E F k θ ε + 2 * ((a-b) * (k * Real.sin θ)) := by
  unfold factor
  rw [soft2_shift minkowski minkowski_symm _ _ _ _ (hq_up E F k θ he hf)]
  simp [transverse,minkowski_apply,Fin.sum_univ_four,pA,pB,pA',pB']
  ring

/-- A small signed probe of a binary outcome around probability one half. -/
def probeSlope (p : ℝ → ℝ) (t : ℝ) := (p t - 1/2) / t

/-- The difference of the two slopes can exist even when the individual
slopes have no limits. A nonzero transverse transfer makes it informative. -/
def Contrast (a b : ℝ) (p q : ℝ → ℝ) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧
    Tendsto (fun t => probeSlope q t - probeSlope p t) (𝓝[>] 0) (𝓝 (2 * ((a-b) * r)))

theorem contrast_of_slopes {a b E F k θ : ℝ} {p q : ℝ → ℝ} {ε : Four → Four → ℝ}
    (he : 0 < E) (hf : 0 < F) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0)
    (base : Tendsto (probeSlope p) (𝓝[>] 0) (𝓝 (factor a b E F k θ ε)))
    (shift : Tendsto (probeSlope q) (𝓝[>] 0)
      (𝓝 (factor a b E F k θ (shift2 minkowski qUp transverse ε)))) :
    Contrast a b p q := by
  refine ⟨k * Real.sin θ,mul_ne_zero hk hθ,?_⟩
  simpa only [difference he hf,add_sub_cancel_left] using shift.sub base

theorem contrast_same_iff (a b : ℝ) (p : ℝ → ℝ) : Contrast a b p p ↔ a = b := by
  constructor
  · rintro ⟨r,hr,lim⟩
    simp only [sub_self] at lim
    have h : 2 * ((a-b) * r) = 0 := tendsto_nhds_unique lim tendsto_const_nhds
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (by norm_num))).resolve_right hr)
  · rintro rfl
    refine ⟨1,one_ne_zero,?_⟩
    simpa only [sub_self,zero_mul,mul_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))

/-- Equality of a pair of records only needs to be known at the tested
settings. The transverse probe then suffices for every collision test. -/
theorem all_tests {a b : ℝ} {p q : ℝ → ℝ} (eq : q = p) (h : Contrast a b p q) :
    Collision a b := by
  subst q
  exact (ScatteringSources.collision_iff a b).mpr ((contrast_same_iff a b p).mp h)
end ChannelReadings
end
end Theory
