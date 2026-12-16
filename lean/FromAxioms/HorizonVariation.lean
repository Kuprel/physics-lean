import FromAxioms.HorizonJet

/-!
# Einstein–Maxwell horizon boundary term

Compare stationary solutions in Gaussian null coordinates corotating
with each solution near the cut. The generator there is the fixed
coordinate vector ∂v. At infinity use a fixed asymptotic frame.
The potential is stationary on the future horizon. No bifurcation
surface or gauge smooth across a bifurcation surface is needed.

Use the Einstein–Maxwell Noether charge and symplectic potential
conventions of Gao, arXiv:gr-qc/0304094, equations (29)–(33).
-/
namespace FromAxioms.HorizonVariation
open HorizonJet HorizonJet.Dir Real
noncomputable section

/-- Area density times (*F)/(4π) in an adapted frame. -/
def flux (p : Point) (μ : ℝ) := μ * p.raised v r / (4*π)

/-- The Komar term and the electromagnetic gauge term. -/
def charge (G : ℝ) (p : Point) (μ : ℝ) :=
  -μ/(16*π*G) * (p.gamma r r v - p.gamma v v v) - flux p μ * (-p.φ)

theorem charge_eq (G : ℝ) (p : Point) (μ : ℝ) :
    charge G p μ = μ*p.κ/(8*π*G) + flux p μ * p.φ := by
  simp [charge,Point.gamma,total,Point.inv,Point.d]
  ring

structure Variation where
  p : ℝ → Point
  area : ℝ → ℝ
  tangential : ℝ → Dir → ℝ
  darea : DifferentiableAt ℝ area 0
  dk : DifferentiableAt ℝ (fun t => (p t).κ) 0
  dφ : DifferentiableAt ℝ (fun t => (p t).φ) 0
  dq : DifferentiableAt ℝ (fun t => flux (p t) (area t)) 0

namespace Variation
variable (V : Variation)

def connection (i j k : Dir) := deriv (fun t => (V.p t).gamma i j k) 0
def potential (i : Dir) := deriv (fun t => if i = v then -(V.p t).φ else V.tangential t i) 0

def gravityTerm :=
  total fun i => total fun j =>
    (V.p 0).inv i j * V.connection r i j - (V.p 0).inv r i * V.connection j i j

def maxwellTerm := total fun i => (V.p 0).raised r i * V.potential i

/-- The pullback of ι_χ Θ with volume orientation dv ∧ dr ∧ dx ∧ dy. -/
def theta (G : ℝ) :=
  -V.area 0/(16*π*G) * V.gravityTerm + V.area 0/(4*π) * V.maxwellTerm

def dQ := deriv (fun t => flux (V.p t) (V.area t)) 0
def dA := deriv V.area 0
def dNoether (G : ℝ) := deriv (fun t => charge G (V.p t) (V.area t)) 0

theorem gravity :
    V.gravityTerm = -2 * deriv (fun t => (V.p t).κ) 0 := by
  simp [gravityTerm,total,connection,Point.gamma,Point.inv,Point.d]
  ring

theorem electromagnetic {G : ℝ} (hg : 0 < G) (he : (V.p 0).Electrovac G) :
    V.maxwellTerm = (V.p 0).raised v r * deriv (fun t => (V.p t).φ) 0 := by
  have neg : deriv (fun t => -(V.p t).φ) 0 = -deriv (fun t => (V.p t).φ) 0 := deriv.neg
  obtain ⟨⟨hx,hy⟩,_⟩ := (V.p 0).zeroth hg he
  simp [maxwellTerm,Point.raised,total,Point.inv,Point.field,hx,hy,potential,neg]

/-- Variations of surface gravity and potential cancel, including when
the background surface gravity is zero. -/
theorem boundary {G : ℝ} (hg : 0 < G) (he : (V.p 0).Electrovac G) :
    V.dNoether G - V.theta G =
      (V.p 0).κ/(8*π*G) * V.dA + (V.p 0).φ * V.dQ := by
  have h := (((V.darea.hasDerivAt.mul V.dk.hasDerivAt).div_const (8*π*G)).add
    (V.dq.hasDerivAt.mul V.dφ.hasDerivAt)).deriv
  simp only [dNoether,charge_eq,theta,gravity,V.electromagnetic hg he,dA,dQ]
  erw [h]
  unfold flux
  ring

end Variation
end
end FromAxioms.HorizonVariation
