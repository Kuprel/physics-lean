import FromAxioms.AnnulusDuality
import FromAxioms.AnnulusWidth
import FromAxioms.BTZInterval

/-!
# Regulated interval entropy from the annulus spectrum

Use conformal equivalence with a boundary CFT on the annulus, with
fixed boundary conditions as ε varies. Each trace is a normalized sum
over the open-channel states. The vacuum overlap produces a constant
log B in the entropy and (1-n) log B in the log trace powers. Subtracting
the boundary constant gives the regulated geodesic comparison.
-/
namespace FromAxioms.Annulus.Channels
open Filter Topology Real ThermalInterval Holography
noncomputable section
variable {ι κ : Type*} {c β ℓ ε n L G : ℝ}
    (C : Channels ι κ c) {f d : ℝ → ℝ}

/-- The replica limit is taken at fixed nonzero cutoff. -/
theorem interval_replica (E : Endpoints f d) (he : 0 < ε) (hl : 2*ε < ℓ) :
    Tendsto (fun n => log (C.states.moment (1/width f ℓ ε) n)/(1-n)) (𝓝[≠] 1)
      (𝓝 (c/6*width f ℓ ε + C.correction (width f ℓ ε))) := by
  rw [← C.entropy (E.width_pos he hl)]
  exact C.states.replica (one_div_pos.mpr (E.width_pos he hl))

theorem interval_powers (E : Endpoints f d) (hl : 0 < ℓ) (hn : 0 < n) :
    Tendsto (fun ε => log (C.states.moment (1/width f ℓ ε) n) -
      (-(c/6)*(n-1/n)*log (d ℓ/ε))) (𝓝[>] 0) (𝓝 ((1-n)*log C.B)) := by
  have h := C.overlap_limit.log C.vacuum.ne'
  have e := (((E.error hl).const_mul (-(c/12)*(n-1/n))).add
    (h.comp ((E.wide hl).atTop_div_const hn))).sub ((h.comp (E.wide hl)).const_mul n)
  rw [mul_zero,zero_add] at e
  rw [sub_mul,one_mul]
  refine e.congr' ?_
  filter_upwards [(E.wide hl).eventually (eventually_gt_atTop (0:ℝ))] with ε hw
  rw [C.powers hw hn]
  simp only [Function.comp_apply]
  ring

theorem interval_entropy (E : Endpoints f d) (hl : 0 < ℓ) :
    Tendsto (fun ε => C.states.entropy (1/width f ℓ ε) - c/3*log (d ℓ/ε))
      (𝓝[>] 0) (𝓝 (log C.B)) := by
  have h := (C.scaling.comp (E.wide hl)).add ((E.error hl).const_mul (c/6))
  rw [mul_zero,add_zero] at h
  refine h.congr fun ε => ?_
  simp only [Function.comp_apply]
  ring

theorem thermal_entropy (hb : 0 < β) (hl : 0 < ℓ) :
    Tendsto (fun ε => C.states.entropy (1/width (cylinderMap β) ℓ ε) -
      ThermalInterval.entropy c β ℓ ε) (𝓝[>] 0) (𝓝 (log C.B)) := by
  exact (C.interval_entropy (thermal hb) hl).congr fun ε => by rw [form]

theorem vacuum_entropy (hl : 0 < ℓ) :
    Tendsto (fun ε => C.states.entropy (1/width id ℓ ε) - c/3*log (ℓ/ε))
      (𝓝[>] 0) (𝓝 (log C.B)) := C.interval_entropy plane hl

theorem match_BTZ (A : Channels ι κ (brownHenneaux L G))
    (hg : G ≠ 0) (hb : 0 < β) (hl : 0 < ℓ) :
    Tendsto (fun ε => A.states.entropy (1/width (cylinderMap β) ℓ ε) - log A.B -
      arcLength L β ℓ ε / (4*G)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((A.thermal_entropy hb hl).sub (btz L G hg hb hl)).sub_const (log A.B)
  rw [sub_zero,sub_self] at h
  exact h.congr fun ε => by ring

theorem match_AdS (A : Channels ι κ (brownHenneaux L G))
    (hg : G ≠ 0) (hl : 0 < ℓ) :
    Tendsto (fun ε => A.states.entropy (1/width id ℓ ε) - log A.B -
      surfaceLength L ℓ ε / (4*G)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((A.vacuum_entropy hl).sub (ads L G ℓ hg hl)).sub_const (log A.B)
  rw [sub_zero,sub_self] at h
  exact h.congr fun ε => by ring
end
end FromAxioms.Annulus.Channels
