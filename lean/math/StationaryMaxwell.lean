import math.GaugeConservation
import math.MaxwellLight

/-!
# From the action to initial values and light transport

There is precisely one gauge class of stationary fields for compatible
data. The integrated energy and momentum fluxes of every representative
obey the same sharp light-ray bound.
-/

namespace Theory.Electrodynamics.Action
noncomputable section
open MaxwellPotential Retarded Poynting NullSlabFlux SlabReadings Set
open scoped ContDiff

def Extremal (s : ℝ) (e b : Spatial) (J A : Covector) : Prop :=
  ContDiff ℝ ∞ A ∧ Stationary J A ∧
    atTime (readings A).1 s = e ∧ atTime (readings A).2 s = b

variable {J A B : Covector} {s : ℝ} {e b : Spatial}

theorem Stationary.fields (hs : Stationary J A) (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ A) :
    MaxwellLaws (readings A).1 (readings A).2 (current J) (charge J) :=
  all_four (potential_laws ha ((stationary_iff hj ha).mp hs)) hj

theorem Extremal.initial (h : Extremal s e b J A) (hj : ContDiff ℝ ∞ J) :
    InitialValue s e b (current J) (charge J) (readings A) :=
  ⟨h.2.1.fields hj h.1,h.2.2⟩

theorem Extremal.orbit (h : Extremal s e b J A) (hj : ContDiff ℝ ∞ J) (B : Covector) :
    Extremal s e b J B ↔ ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ B-A = fderiv ℝ χ := by
  constructor
  · intro hb
    exact (gauge_iff h.1 hb.1).mp ((readings_eq h.1 hb.1).mp
      (evolution_unique (regular_current hj) (hb.initial hj) (h.initial hj)))
  · rintro ⟨χ,hχ,he⟩
    have hb : ContDiff ℝ ∞ B := by
      rw [sub_eq_iff_eq_add.mp he]
      exact (gradient_smooth hχ).add h.1
    have hf := (gauge_iff h.1 hb).mpr ⟨χ,hχ,he⟩
    refine ⟨hb,(stationary_iff hj hb).mpr ?_,?_⟩
    · rw [Retarded.Maxwell,hf]
      exact (stationary_iff hj h.1).mp h.2.1
    · rw [(readings_eq h.1 hb).mpr hf]
      exact h.2.2

theorem variational_cauchy (s : ℝ) (he : SmoothData e) (hb : SmoothData b) (hj : ContDiff ℝ ∞ J) :
    Compatible s e b (current J) (charge J) ↔
      ∃ A, Lorenz A ∧ Extremal s e b J A ∧ ∀ B, Extremal s e b J B ↔
        ∃ χ : Scalar, ContDiff ℝ ∞ χ ∧ B-A = fderiv ℝ χ := by
  constructor
  · intro hc
    obtain ⟨A,ha,_⟩ := (lorenz_cauchy s he hb hj).mp hc
    have h : Extremal s e b J A :=
      ⟨ha.1,(stationary_iff hj ha.1).mpr ha.2.2.1,ha.2.2.2⟩
    exact ⟨A,ha.2.1,h,h.orbit hj⟩
  · rintro ⟨A,_,h,_⟩
    exact necessary (regular_current hj) (regular_charge hj) (h.initial hj)

theorem Stationary.transport (hs : Stationary J A) (hj : ContDiff ℝ ∞ J)
    (ha : ContDiff ℝ ∞ A) (w : Space) {L : ℝ} (hL : 0 < L) :
    let E := (readings A).1
    let B := (readings A).2
    let U := sideEnergy E B (current J) w
    let V := sideForce E B (current J) (charge J) w
    let bound := NullSlabFlux.initial (energy 1 1 E B ∘ line w) L -
      NullSlabFlux.initial (flow 1 E B 0 ∘ line w) L
    Integrated (slab E B w) U V ∧ NullStress.outgoing (slab E B w) U V L ≤ bound ∧
      (NullStress.outgoing (slab E B w) U V L = bound ↔
        ∀ r ∈ Icc (0:ℝ) L, let p := line w (r,r)
          E 1 p = B 2 p ∧ E 2 p = - B 1 p) :=
  let h := hs.fields hj ha
  ⟨integrated w h,outgoing_bound w h hL.le,outgoing_eq_iff w h hL⟩

end
end Theory.Electrodynamics.Action
