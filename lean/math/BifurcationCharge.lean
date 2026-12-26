import math.GravityCharge

/-!
# Pullback to the bifurcation surface

Use an oriented orthonormal frame adapted to the normal plane (0,1)
at each event. The binormal has ε₀₁ = 1. At a fixed point of the Killing
flow its derivative is a Lorentz generator. It kills the tangent plane,
so it is a pure boost of rate κ. This determines which derivative of the
curvature Lagrangian the Noether charge measures.
-/

namespace Theory.BifurcationCharge
noncomputable section
open NoetherPotential CovariantDensity GravityCharge

abbrev Index := Fin 4
abbrev Curv := Riem 4 ℝ

def sign (i : Index) : ℝ := if i = 0 then -1 else 1
def boost (i j : Index) : ℝ :=
  if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then 1 else 0

/-- Insert the unit normal boost in the oriented normal curvature plane. -/
def plane (H : Index → Index → ℝ) : Curv := fun a b i j =>
  (if a = 0 then if b = 1 then H i j else 0 else 0) -
  (if a = 1 then if b = 0 then H i j else 0 else 0)

def pair (K V : Curv) := ∑ a, ∑ b, ∑ i, ∑ j, K a b i j * V a b i j

theorem pair_plane (K : Curv) (H : Index → Index → ℝ) :
    pair K (plane H) = ∑ i, ∑ j, (K 0 1 i j - K 1 0 i j) * H i j := by
  simp only [pair,plane,mul_sub,mul_ite,mul_zero,sub_mul,Finset.sum_sub_distrib,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Differential in the curvature slot, keeping the other fields fixed. -/
def Gradient (f : Curv → ℝ) (R K : Curv) : Prop :=
  ∀ V : Curv, HasDerivAt (fun t : ℝ => f (R + t • V)) (pair K V) 0

/-- One orthonormal chart per surface event is sufficient. -/
structure Event (ι A : Type*) [CommRing A] [Algebra ℝ A] where
  D : Chart 4 A
  T : Theory 4 ι A
  ξ : Vec 4 A
  ev : A →ₐ[ℝ] ℝ

namespace Event

variable {A ι : Type*} [CommRing A] [Algebra ℝ A] (p : Event ι A)

def R : Curv := fun a b i j =>
  p.ev (Curvature.curvature p.D.d (fun c u v => p.T.Γ (c,u,v)) a b i j)

def momentum : Curv := fun a b i j => p.ev (p.T.K a b i j)
def velocity (i j : Index) := p.ev (p.D.d j (p.ξ i))

/-- At the fixed surface the connection term in ∇ξ vanishes. The Killing
equation written with the adapted metric is an equation on first derivatives. -/
structure Fixed (κ : ℝ) : Prop where
  zero : ∀ i, p.ev (p.ξ i) = 0
  killing : ∀ i j, sign i * p.velocity i j + sign j * p.velocity j i = 0
  tangent : ∀ i j : Index, 2 ≤ j.val → p.velocity i j = 0
  gravity : p.velocity 1 0 = κ

variable {p} {κ : ℝ}

theorem Fixed.normal (h : p.Fixed κ) (i j : Index) :
    p.velocity i j = κ * boost i j := by
  have k := h.killing i j
  have t (u : Index) : p.velocity u ⟨2,by decide⟩ = 0 := h.tangent u 2 (by decide)
  have s (u : Index) : p.velocity u ⟨3,by decide⟩ = 0 := h.tangent u 3 (by decide)
  have t' (u : Index) : p.velocity u 2 = 0 := t u
  have s' (u : Index) : p.velocity u 3 = 0 := s u
  fin_cases i <;> fin_cases j <;>
    norm_num [sign,boost,t,s,t',s',h.gravity] at k ⊢ <;> linarith

variable [Fintype ι] (p)

/-- Contraction with half the binormal in the adapted frame, per unit area. -/
def pullback :=
  (p.ev (charge p.D p.T p.ξ 0 1) - p.ev (charge p.D p.T p.ξ 1 0)) / 2

structure Stationary (κ : ℝ) : Prop extends p.Fixed κ where
  covariance : p.T.Covariant p.D
  equations : p.T.OnShell p.D
  tensors : Tensorial p.D p.T

variable {p}

theorem Stationary.pullback_eq (h : p.Stationary κ) :
    p.pullback = κ * pair p.momentum (plane boost) := by
  have hs := skew p.D p.T h.covariance h.equations h.tensors p.ξ 1 0
  rw [pullback,hs,map_neg,at_zero p.D p.T h.tensors p.ev p.ξ h.zero,pair_plane]
  rw [show ∀ z : ℝ, (z - -z) / 2 = z from fun z => by ring]
  simp only [Finset.mul_sum,momentum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← velocity, h.toFixed.normal]
  ring

/-- The charge density is κ times the directional derivative of the
gravitational density in the normal curvature plane. -/
theorem Stationary.wald (h : p.Stationary κ) {f : Curv → ℝ}
    (df : Gradient f p.R p.momentum) :
    p.pullback = κ * deriv (fun t : ℝ => f (p.R + t • plane boost)) 0 := by
  rw [h.pullback_eq,(df (plane boost)).deriv]

end Event

end
end Theory.BifurcationCharge
