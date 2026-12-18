import math.MaxwellSymmetricSystem
import math.MaxwellCauchy

/-!
# Propagation of the two Maxwell constraints with a variable metric

The divergence is taken on flux densities. All metric derivatives in
the evolution occur inside curls. No hypothesis on spatial topology
or existence of a potential is used.
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

variable {F : Frame} {D B j : Triplet} {ρ : Scalar}

structure Evolution (F : Frame) (j D B : Triplet) : Prop where
  electric : Regular D
  magnetic : Regular B
  laws : ∀ p, EvolutionAt F j D B p

structure MaxwellField (F : Frame) (j : Triplet) (ρ : Scalar) (D B : Triplet) : Prop
    extends Evolution F j D B where
  gauss : div D = ρ
  closed : div B = 0

namespace Evolution
variable (e : Evolution F j D B)
include e

theorem ampere : diff T D = rot (apply3 F.G B) - j :=
  field_ext (fun p => (e.laws p).1)

theorem faraday : diff T B = -rot (apply3 F.G D) :=
  field_ext (fun p => (e.laws p).2)

theorem electric_rate (hj : Regular j) : dir T (div D) = -div j := by
  have h := smooth_apply3 F.smooth_G e.magnetic
  rw [dir_div e.electric,e.ampere,div_sub h.rot hj,div_rot h,zero_sub]

theorem magnetic_rate : dir T (div B) = 0 := by
  rw [dir_div e.magnetic,e.faraday,div_neg,
    div_rot (smooth_apply3 F.smooth_G e.electric),neg_zero]

/-- Conservation makes even a nonzero initial constraint error constant. -/
theorem constraint (hj : Regular j) (hr : ContDiff ℝ ∞ ρ)
    (hc : dir T ρ + div j = 0) (s t : ℝ) (x : Space) :
    div D (t,x) - ρ (t,x) = div D (s,x) - ρ (s,x) ∧ div B (t,x) = div B (s,x) := by
  have hz : dir T (div D - ρ) = 0 := by
    rw [dir_sub e.electric.div hr,e.electric_rate hj,eq_neg_of_add_eq_zero_left hc,sub_self]
  exact ⟨constant_time (e.electric.div.sub hr) hz x t s,
    constant_time e.magnetic.div e.magnetic_rate x t s⟩

/-- On any time slice the admissibility condition is precisely the
same conserved source and the two spatial flux tests as in flat space. -/
theorem propagate (hj : Regular j) (hr : ContDiff ℝ ∞ ρ) (a : ℝ) :
    MaxwellField F j ρ D B ↔ Compatible a (atTime D a) (atTime B a) j ρ := by
  constructor
  · intro h
    refine ⟨?_,fun x => ?_,fun x => ?_⟩
    · rw [← h.gauss,e.electric_rate hj,neg_add_cancel]
    · rw [← slice_div e.electric,h.gauss]
    rw [← slice_div e.magnetic,h.closed]; rfl
  rintro ⟨hc,he,hb⟩
  refine ⟨e,?_,?_⟩
  · funext ⟨t,x⟩
    exact sub_eq_zero.mp ((e.constraint hj hr hc a t x).1.trans
      (sub_eq_zero.mpr ((slice_div e.electric a x).trans (he x))))
  funext ⟨t,x⟩
  exact (e.constraint hj hr hc a t x).2.trans ((slice_div e.magnetic a x).trans (hb x))

end Evolution

end
end Theory.CurvedMaxwell
