import Mathlib
import math.Irreducible

/-!
# Zeroth laws in Gaussian null coordinates

At r = 0 write the stationary metric as
  2 dv dr − 2 r κ dv² + 2 r h_A dv dx^A + γ_AB dx^A dx^B + O(r²)
in the v components. The generator is ∂v. The first and second derivatives
of the transverse metric and the second radial derivatives are free.
Only the horizon values of the v row of Ricci enter the proof.
-/
namespace Theory.HorizonJet
noncomputable section

inductive Dir where
  | v | r | x | y
  deriving DecidableEq
open Dir

def total (f : Dir → ℝ) := f v + f r + f x + f y

structure Point where
  κ : ℝ
  φ : ℝ
  dk : Dir → ℝ
  dφ : Dir → ℝ
  h : Dir → ℝ
  transverse : Dir → Dir → ℝ
  first : Dir → Dir → Dir → ℝ
  second : Dir → Dir → Dir → Dir → ℝ
  electric : ℝ
  magnetic : Dir → Dir → ℝ

namespace Point
variable (p : Point)

def inv (i j : Dir) : ℝ :=
  match i, j with
  | v,r | r,v => 1
  | v,_ | _,v | r,_ | _,r => 0
  | _,_ => p.transverse i j

/-- ∂_a g_ij at r = 0. -/
def d (a i j : Dir) : ℝ :=
  if a = v ∨ i = r ∨ j = r then 0 else
  if i = v then
    if a = r then (if j = v then -2*p.κ else p.h j) else 0
  else if j = v then (if a = r then p.h i else 0)
  else p.first a i j

/-- ∂_a ∂_b g_ij. Only the mixed derivatives of g_vv are needed
among the second derivatives having a radial index. -/
def dd (a b i j : Dir) : ℝ :=
  if a = v ∨ b = v ∨ i = r ∨ j = r then 0 else
  if (i = v ∨ j = v) ∧ a ≠ r ∧ b ≠ r then 0 else
  if i = v ∧ j = v ∧ a ≠ b then -2*p.dk (if a = r then b else a)
  else p.second a b i j

def di (a i j : Dir) :=
  -total fun k => p.inv i k * total fun l => p.d a k l * p.inv l j

def gamma (i j k : Dir) :=
  (total fun l => p.inv i l * (p.d j k l + p.d k j l - p.d l j k))/2

def dg (a i j k : Dir) :=
  (total fun l => p.di a i l * (p.d j k l + p.d k j l - p.d l j k)
    + p.inv i l * (p.dd a j k l + p.dd a k j l - p.dd a l j k))/2

def ricci (i j : Dir) :=
  total fun k => p.dg k k i j - p.dg j k i k +
    total fun l => p.gamma k k l * p.gamma l i j - p.gamma k j l * p.gamma l i k

theorem acceleration (i : Dir) : p.gamma i v v = if i = v then p.κ else 0 := by
  cases i <;> simp [gamma,total,inv,d]

set_option maxHeartbeats 5000000 in
theorem components :
    p.ricci v v = 0 ∧ p.ricci v x = -p.dk x ∧ p.ricci v y = -p.dk y := by
  simp [ricci,total,dg,gamma,di,inv,d,dd]
  constructor
  · ring
  constructor <;> ring

/-- Φ = −A_v in a stationary gauge, so F_vA = ∂_A Φ. -/
def field (i j : Dir) : ℝ :=
  match i,j with
  | v,v => 0
  | v,r => -p.electric
  | r,v => p.electric
  | v,_ => p.dφ j
  | _,v => -p.dφ i
  | _,_ => p.magnetic i j

def raised (i j : Dir) :=
  total fun a => p.inv i a * total fun b => p.inv j b * p.field a b

def stress (j : Dir) :=
  total fun a => p.field v a * total fun b => p.inv a b * p.field j b

/-- The induced two-metric is positive definite. For tangent j the
trace term in Einstein–Maxwell vanishes because g_vj = 0. -/
structure Electrovac (G : ℝ) : Prop where
  definite : ∀ u w : ℝ, u * (p.transverse x x * u + p.transverse x y * w) +
    w * (p.transverse y x * u + p.transverse y y * w) = 0 → u = 0 ∧ w = 0
  einstein : ∀ j, j ≠ r → p.ricci v j = 2*G*p.stress j

theorem zeroth {G : ℝ} (hg : 0 < G) (h : p.Electrovac G) :
    (p.dφ x = 0 ∧ p.dφ y = 0) ∧ (p.dk x = 0 ∧ p.dk y = 0) := by
  obtain ⟨hv,hx,hy⟩ := p.components
  have hz : p.stress v = 0 := (mul_eq_zero.mp ((h.einstein v (by decide)).symm.trans hv)).resolve_left
    (by positivity)
  have e := h.definite (p.dφ x) (p.dφ y) (by simpa [stress,total,inv,field] using hz)
  rw [h.einstein x (by decide)] at hx
  rw [h.einstein y (by decide)] at hy
  simp [stress,total,inv,field,e.1,e.2] at hx hy
  exact ⟨e,by linarith,by linarith⟩

end Point

/-- Any two surface points can be joined by a differentiable curve.
The two velocity components refer to the local transverse chart. -/
def ConnectedSection {X : Type} (p : X → Point) :=
  ∀ a b : X, ∃ (c : ℝ → X) (u w : ℝ → ℝ), c 0 = a ∧ c 1 = b ∧
    (∀ t, HasDerivAt (fun s => (p (c s)).κ)
      (u t * (p (c t)).dk x + w t * (p (c t)).dk y) t) ∧
    (∀ t, HasDerivAt (fun s => (p (c s)).φ)
      (u t * (p (c t)).dφ x + w t * (p (c t)).dφ y) t)

theorem constant {X : Type} {p : X → Point} {G : ℝ} (hg : 0 < G)
    (hc : ConnectedSection p) (h : ∀ a, (p a).Electrovac G) (a b : X) :
    (p a).κ = (p b).κ ∧ (p a).φ = (p b).φ := by
  obtain ⟨c,u,w,ha,hb,hk,hp⟩ := hc a b
  have flat (f : ℝ → ℝ) (d : ∀ t, HasDerivAt f 0 t) : f 0 = f 1 :=
    is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 0 1
  rw [← ha,← hb]
  constructor
  · apply flat (fun t => (p (c t)).κ)
    intro t
    obtain ⟨_,h₁,h₂⟩ := (p (c t)).zeroth hg (h _)
    simpa [h₁,h₂] using hk t
  · apply flat (fun t => (p (c t)).φ)
    intro t
    obtain ⟨⟨h₁,h₂⟩,_⟩ := (p (c t)).zeroth hg (h _)
    simpa [h₁,h₂] using hp t

end
end Theory.HorizonJet
