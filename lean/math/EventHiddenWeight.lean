import math.EventBlindProfiles
import math.EventRadialTravel

/-!
# Hiding an exact change of radial profile in the optical integrals

Multiply the light propagation weight by 1 + f. At fixed lapse
each selected angle and travel time is linear in this multiplier.
A positive multiplier preserves radial regularity.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Optics intervalIntegral

variable {G : Exterior} {U : Factor G} {R : ℝ} {f : jets R}

def factorAt (f : jets R) (r : ℝ) := 1+(f.val r).1
def Good (f : jets R) := ∀ r, 0 < factorAt f r

def altered (U : Factor G) (f : jets R) (h : Good f) : Factor G where
  D r := U.D r / factorAt f r ^ 2
  E r := U.E r / factorAt f r ^ 2 - U.D r * (f.val r).2 / factorAt f r ^ 3
  pos r v := div_pos (U.pos r v) (sq_pos_of_pos (h r))
  deriv r v := by
    have k : HasDerivAt (factorAt f) (f.val r).2 r := (f.property.2.1 r).const_add _
    apply ((U.deriv _ v).div (k.pow 2) (sq_pos_of_pos (h r)).ne').congr_deriv
    have p := h r
    norm_num
    field_simp

theorem unchanged (U : Factor G) (h : Good f) {r : ℝ} (e : f.val r = 0) :
    (altered U f h).D r = U.D r ∧ (altered U f h).E r = U.E r := by
  simp [altered,factorAt,e]

theorem weight (U : Factor G) (h : Good f) {r : ℝ} (p : √G.h < r) :
    (altered U f h).weight r = U.weight r * factorAt f r := by
  have k := h r
  rw [Factor.weight,Factor.weight,Factor.root,Factor.root]
  change (√(U.D r/factorAt f r^2))⁻¹ = _
  rw [sqrt_div (U.pos r p).le,sqrt_sq k.le,inv_div,div_eq_mul_inv,mul_comm]

theorem equal_integrals (k : Kernel) (p : k.read R f = 0)
    {w : ℝ → ℝ} (e : ∀ r ∈ Icc k.a k.b, w r = k.w r*factorAt f r) :
    (∫ r in k.a..k.b, w r) = ∫ r in k.a..k.b, k.w r := by
  change (∫ r in k.a..k.b, k.w r*(f.val r).1) = 0 at p
  have v := integral_add (μ:=MeasureTheory.volume) (k.cont.intervalIntegrable_of_Icc k.order)
    ((k.regular f).intervalIntegrable_of_Icc k.order)
  rw [p,add_zero] at v
  refine Eq.trans (integral_congr ?_) v
  intro r hr
  rw [uIcc_of_le k.order] at hr
  rw [e r hr,factorAt,mul_add,mul_one]

def time (U : Factor G) (F : Flash G) {u : ℝ} (p : Valid G u) : Kernel :=
  ⟨F.s,F.o,U.time u,F.span.le,(U.time_cont p.clear).mono (below_arc F.inner)⟩

def angle (U : Factor G) (F : Flash G) {u : ℝ} (p : Valid G u) : Kernel :=
  ⟨F.s,F.o,U.turn u,F.span.le,(U.turn_cont p.clear).mono (below_arc F.inner)⟩

variable {F : Flash G} {u : ℝ}

theorem same_duration (h : Good f) (p : Valid G u)
    (d : (time U F p).read R f = 0) : (altered U f h).duration F u = U.duration F u := by
  apply equal_integrals (time U F p) d (w:=(altered U f h).time u)
  intro r x
  change _ = U.time u r * _
  rw [Factor.time,weight U h (F.inner.trans_le x.1),Factor.time]
  ring

theorem same_bend (h : Good f) (p : Valid G u)
    (d : (angle U F p).read R f = 0) : (altered U f h).bend F u = U.bend F u := by
  apply equal_integrals (angle U F p) d (w:=(altered U f h).turn u)
  intro r x
  change _ = U.turn u r * _
  rw [Factor.turn,weight U h (F.inner.trans_le x.1),Factor.turn]
  ring

end
end Theory.EventGeometry.Spherical.Radial.Perturb
