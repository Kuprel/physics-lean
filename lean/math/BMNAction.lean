import math.BMNCylinder

/-!
# The transverse action and its first variation
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real MeasureTheory

/-- A real transverse component on the cylinder, with continuous first
partials and matching values at the spatial seam. -/
structure Sheet where
  x : Profile
  t : Profile
  s : Profile
  cx : Continuous x
  ct : Continuous t
  cs : Continuous s
  time : ∀ r σ, HasDerivAt (fun z => x (z,σ)) (t (r,σ)) r
  space : ∀ r σ, HasDerivAt (fun z => x (r,z)) (s (r,σ)) σ
  closed : ∀ r, x (r,π) = x (r,-π)

def Fixed (V : Sheet) := ∀ σ, V.x (-1,σ) = 0 ∧ V.x (1,σ) = 0

def vary (X V : Sheet) (a : ℝ) : Sheet where
  x p := X.x p + a*V.x p
  t p := X.t p + a*V.t p
  s p := X.s p + a*V.s p
  cx := X.cx.add (continuous_const.mul V.cx)
  ct := X.ct.add (continuous_const.mul V.ct)
  cs := X.cs.add (continuous_const.mul V.cs)
  time r σ := (X.time r σ).add ((V.time r σ).const_mul a)
  space r σ := (X.space r σ).add ((V.space r σ).const_mul a)
  closed r := by rw [X.closed,V.closed]

/-- Input from the bosonic string action in light cone gauge. The spatial
coordinate runs from −π to π. The two derivatives of x⁻ are d and e. -/
def lagrangian (g x t s d e : ℝ) :=
  (wave x 0 1 d t 0 0 0 - g*wave x 0 0 e s 0 0 0)/2

def density (g : ℝ) (X : Sheet) (p : Point) :=
  lagrangian g (X.x p) (X.t p) (X.s p) 0 0

theorem transverse (g : ℝ) (X : Sheet) (p : Point) (d e : ℝ) :
    lagrangian g (X.x p) (X.t p) (X.s p) d e = density g X p - 2*d ∧
    density g X p = ((X.t p)^2 - g*(X.s p)^2 - (X.x p)^2)/2 := by
  unfold density lagrangian wave
  constructor <;> ring

def pairing (g : ℝ) (X V : Sheet) (p : Point) :=
  X.t p*V.t p - g*(X.s p*V.s p) - X.x p*V.x p

def action (g : ℝ) (X : Sheet) := ∫ p, density g X p ∂measure

def Stationary (g : ℝ) (X : Sheet) :=
  ∀ V, Fixed V → HasDerivAt (fun a => action g (vary X V a)) 0 0

theorem density_cont (g : ℝ) (X : Sheet) : Continuous (density g X) := by
  simp_rw [show density g X = fun p => ((X.t p)^2 - g*(X.s p)^2 - (X.x p)^2)/2
    from funext (fun p => (transverse g X p 0 0).2)]
  exact (((X.ct.pow 2).sub (continuous_const.mul (X.cs.pow 2))).sub
    (X.cx.pow 2)).div_const _

theorem pairing_cont (g : ℝ) (X V : Sheet) : Continuous (pairing g X V) :=
  ((X.ct.mul V.ct).sub (continuous_const.mul (X.cs.mul V.cs))).sub (X.cx.mul V.cx)

theorem polynomial (g : ℝ) (X V : Sheet) (a : ℝ) :
    action g (vary X V a) =
    action g X + a*(∫ p, pairing g X V p ∂measure) + a^2*action g V := by
  have h : density g (vary X V a) =
      fun p => density g X p + a*pairing g X V p + a^2*density g V p := by
    funext p
    rw [(transverse g _ p 0 0).2,(transverse g X p 0 0).2,(transverse g V p 0 0).2]
    simp only [pairing,vary]
    ring
  have i := finite (density_cont g X)
  have j := (finite (pairing_cont g X V)).const_mul a
  have k := (finite (density_cont g V)).const_mul (a^2)
  unfold action
  rw [h,integral_add (f := fun p => density g X p + a*pairing g X V p) (i.add j) k,integral_add i j,integral_const_mul,integral_const_mul]

theorem first_variation (g : ℝ) (X V : Sheet) :
    HasDerivAt (fun a => action g (vary X V a)) (∫ p, pairing g X V p ∂measure) 0 := by
  simp_rw [polynomial]
  have d := hasDerivAt_id' (0:ℝ)
  simpa using! (((d.mul_const (∫ p, pairing g X V p ∂measure)).const_add (action g X)).add
    ((d.pow 2).mul_const (action g V)))

end
end Theory.PlaneWave
