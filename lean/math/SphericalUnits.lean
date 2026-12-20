import math.SphericalHeat

/-!
# Changing units in the spherical calculation

Each factor multiplies the numerical reading of a length, a mass, a
time or a temperature. All four factors can be chosen independently.
The choice setting all four constants to one is unique. A change of
units cannot change escape or dimensionless entropy.
-/
namespace Theory.Spherical
noncomputable section
set_option autoImplicit false
open Real Schwarzschild

@[ext] structure Units where
  length : ℝ
  mass : ℝ
  time : ℝ
  temp : ℝ
  hl : 0 < length
  hm : 0 < mass
  ht : 0 < time
  hk : 0 < temp

namespace Units
variable (d : Units)

def gravity (G : ℝ) := G*d.length^3/(d.mass*d.time^2)
def action (h : ℝ) := h*d.mass*d.length^2/d.time
def speed (c : ℝ) := c*d.length/d.time
def boltzmann (k : ℝ) := k*d.mass*d.length^2/(d.time^2*d.temp)

variable {G c h k M : ℝ}

theorem positive (hg : 0 < G) (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) :
    0 < d.gravity G ∧ 0 < d.speed c ∧ 0 < d.action h ∧ 0 < d.boltzmann k := by
  have := d.hl
  have := d.hm
  have := d.ht
  have := d.hk
  unfold gravity speed action boltzmann
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem radius (hc : 0 < c) (G M : ℝ) :
    threshold (d.gravity G) (d.speed c) (d.mass*M) = d.length * threshold G c M := by
  have := d.hl
  have := d.hm
  have := d.ht
  unfold threshold gravity speed
  field_simp

theorem escape_invariant (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) (r : ℝ) :
    Escapes (lengthMass (d.gravity G) (d.speed c) (d.mass*M)) (d.length*r) ↔
      Escapes (lengthMass G c M) r := by
  obtain ⟨a,b,_⟩ := d.positive hg hc one_pos one_pos
  rw [escape a b (mul_pos d.hm hm),d.radius hc,escape hg hc hm,mul_lt_mul_iff_right₀ d.hl]

theorem readouts (hg : 0 < G) (hc : 0 < c) (hm : 0 < M) (hh : 0 < h) (hk : 0 < k) :
    let g := d.gravity G
    let v := d.speed c
    let a := d.action h
    let b := d.boltzmann k
    let m := d.mass*M
    period g v m = d.time * period G c M ∧
    Unruh.kmsTemperature a b (period g v m) = d.temp * Unruh.kmsTemperature h k (period G c M) ∧
    sphereArea (threshold g v m) = d.length^2 * sphereArea (threshold G c M) ∧
    thermal g a v b m / b = thermal G h c k M / k := by
  intro g v a b m
  obtain ⟨ag,av,aa,ab⟩ := d.positive hg hc hh hk
  have am := mul_pos d.hm hm
  have := d.hl
  have := d.hm
  have := d.ht
  have := d.hk
  have e : period g v m = d.time * period G c M := by
    unfold period
    rw [d.radius hc,Unruh.surfaceGravity_eq _ _
      (by unfold threshold; positivity), Unruh.surfaceGravity_eq _ _ (by unfold threshold; positivity)]
    unfold v speed
    field_simp
  refine ⟨e,?_,?_,?_⟩
  · rw [e]
    unfold Unruh.kmsTemperature a b action boltzmann
    have hp : 0 < period G c M := by
      have gpos := HorizonCutoff.gravity_pos hc (show 0 < threshold G c M by unfold threshold; positivity)
      unfold period
      positivity
    field_simp
  · rw [d.radius hc,sphere_area,sphere_area]
    ring
  rw [value ag av am aa ab, value hg hc hm hh hk]
  unfold b gravity action speed boltzmann
  field_simp

def Natural (G h c k : ℝ) : Prop :=
  d.gravity G = 1 ∧ d.action h = 1 ∧ d.speed c = 1 ∧ d.boltzmann k = 1

theorem forced (hg : 0 < G) (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) :
    d.Natural G h c k ↔ d.length = √(c^3/(G*h)) ∧ d.time = c*d.length ∧
      d.mass = G*d.length/c^2 ∧ d.temp = k*d.mass/c^2 := by
  have := d.hl
  have := d.hm
  have := d.ht
  have := d.hk
  unfold Natural gravity action speed boltzmann
  rw [show c*d.length/d.time = 1 ↔ c*d.length = d.time from div_eq_one_iff_eq d.ht.ne']
  constructor
  · rintro ⟨eg,eh,et,ek⟩
    rw [←et] at eg eh ek
    have em : d.mass = G*d.length/c^2 := by
      field_simp at eg ⊢
      linarith
    rw [em] at eh
    refine ⟨?_,et.symm,em,?_⟩
    · rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) d.hl.le]
      field_simp at eh ⊢
      linarith
    · field_simp at ek ⊢
      linarith
  · rintro ⟨el,et,em,ek⟩
    have hl2 : d.length^2 = c^3/(G*h) := by rw [el,sq_sqrt (by positivity)]
    rw [et,ek,em]
    refine ⟨?_,?_,rfl,?_⟩
    · field_simp
    · field_simp at hl2 ⊢
      linarith
    · field_simp

theorem natural_units (hg : 0 < G) (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) :
    ∃! d : Units, d.Natural G h c k := by
  let l := √(c^3/(G*h))
  have lp : 0 < l := by unfold l; positivity
  let u : Units := ⟨l,G*l/c^2,c*l,k*(G*l/c^2)/c^2,
    lp,by positivity,by positivity,by positivity⟩
  refine ⟨u,(u.forced hg hc hh hk).mpr ⟨rfl,rfl,rfl,rfl⟩,?_⟩
  intro a ha
  obtain ⟨el,et,em,ek⟩ := (a.forced hg hc hh hk).mp ha
  ext <;> simp [u,l,ek,em,et,el]

end Units
end
end Theory.Spherical
