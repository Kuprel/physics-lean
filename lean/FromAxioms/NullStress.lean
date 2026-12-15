import FromAxioms.NullSlabFlux
import FromAxioms.Bekenstein
import FromAxioms.Wigner

/-!
# The stress flux of an isolated slab in an adapted frame

Use c = 1 and signature (−,+,+,+). For the rightward null cut t = x
the density T(k,k) is ρ − 2j + p, where j is the longitudinal momentum
density and p the normal stress. Subtract the two conservation laws
before integrating. The normal stress contributes even for a stationary
body, and it is essential in the boundary term.
-/

namespace FromAxioms.NullStress
noncomputable section
open NullSlabFlux LightSheets Horizon Matrix Set MeasureTheory

abbrev Stress := ℝ × ℝ → Form
abbrev Four := Fin 4 → ℝ

def energy (T : Stress) : Profile := fun z => T z 0 0
def current (T : Stress) : Profile := fun z => -T z 0 1
def pressure (T : Stress) : Profile := fun z => T z 1 1
def nullFlux (T : Stress) : Profile := fun z => quad (T z) ray

/-- A pair of continuity equations. The side terms are the transverse
divergences of energy flux and of longitudinal momentum flux. -/
structure Conserved (T : Stress) (sideE sideP : Profile) : Prop where
  cont : Continuous T
  symm : ∀ z, T z 1 0 = T z 0 1
  law : ∃ a b c d : Profile, Continuous a ∧ Continuous b ∧ Continuous c ∧ Continuous d ∧
    (∀ t x, HasDerivAt (fun s => energy T (s,x)) (a (t,x)) t) ∧
    (∀ t x, HasDerivAt (fun s => current T (t,s)) (b (t,x)) x) ∧
    (∀ t x, HasDerivAt (fun s => current T (s,x)) (c (t,x)) t) ∧
    (∀ t x, HasDerivAt (fun s => pressure T (t,s)) (d (t,x)) x) ∧
    (∀ z, a z + b z + sideE z = 0) ∧ (∀ z, c z + d z + sideP z = 0)

variable {T : Stress} {s u : Profile} {L : ℝ}

theorem contraction (h : Conserved T s u) :
    nullFlux T = (energy T - current T) - (current T - pressure T) := by
  funext z
  simp [nullFlux,ray,quad_vec,energy,current,pressure,h.symm]
  ring

def outgoing (T : Stress) (s u : Profile) (L : ℝ) :=
  face (current T - pressure T) L + through (s-u) L

theorem cut_eq (h : Conserved T s u) (hl : 0 ≤ L) :
    cut (nullFlux T) L = initial (energy T) L - initial (current T) L - outgoing T s u L := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ht,hx,ht',hx',he,hp⟩ := h.law
  have hρ : Continuous (energy T) := h.cont.matrix_elem _ _
  have hj : Continuous (current T) := (h.cont.matrix_elem _ _).neg
  have hσ : Continuous (pressure T) := h.cont.matrix_elem _ _
  rw [contraction h,outgoing,← initial_sub L hρ hj]
  refine Eq.trans (balance (a := a-c) (b := b-d) (side := s-u) hl (hρ.sub hj) (hj.sub hσ)
    (ha.sub hc) (hb.sub hd) (fun t x => (ht t x).sub (ht' t x))
    (fun t x => (hx t x).sub (hx' t x)) ?_) (by ring)
  intro z
  simp only [Pi.sub_apply]
  linarith [he z,hp z]

/-- Vanishing of the outward energy and pressure flux through x = L.
The transverse flux need only cancel after transverse integration. -/
theorem end_zero (hl : 0 ≤ L)
    (hj : ∀ t ∈ Icc 0 L, current T (t,L) = 0)
    (hp : ∀ t ∈ Icc 0 L, pressure T (t,L) = 0) :
    face (current T - pressure T) L = 0 := by
  unfold face
  conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := L) (μ := volume) (E := ℝ)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hl]
  exact fun t ht => by simp [hj t ht,hp t ht]

def mass (P : Four) := Real.sqrt (-Wigner.interval P)

theorem frame_invariant (A : Wigner.timeKeeping) (P : Four) :
    mass (Wigner.toMatrix A *ᵥ P) = mass P := by
  rw [mass,(Wigner.isFrame_toMatrix A).interval_mulVec]
  rfl

theorem rest_frame {P : Four} (he : 0 < P 0) (ht : Wigner.interval P < 0) :
    ∃ A : Wigner.timeKeeping, Wigner.toMatrix A *ᵥ P = ![mass P,0,0,0] := by
  have hm : 0 < mass P := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hi : Wigner.interval P = -(mass P)^2 := by
    rw [mass, Real.sq_sqrt (neg_nonneg.mpr ht.le),neg_neg]
  refine ⟨Wigner.mkFrame _ (Wigner.boost_isFrame hm hi he).inv
    (by rw [Wigner.frameInv_zero_zero]; exact Wigner.boost_time hm he),?_⟩
  rw [Wigner.toMatrix_mkFrame]
  exact Wigner.frameInv_boost_mulVec hm hi he

def AtRest (P : Four) : Prop := 0 ≤ P 0 ∧ P 1 = 0 ∧ P 2 = 0 ∧ P 3 = 0

theorem rest_value {P : Four} (h : AtRest P) : P 0 - P 1 = mass P := by
  simp [mass,Wigner.interval,h.2.1,h.2.2.1,h.2.2.2,Real.sqrt_sq h.1]

end
end FromAxioms.NullStress
