import math.EventGlobalVacuum
import math.EventTwinSky

/-!
# A third clock beyond both reference orbits

Choose an additional orbit by a dimensionless tide ratio alone.
The two reference tables then predict the absolute scale of its
rotation, its squared radius and the size of its optical cap.
No value at the third location was used to fit the exterior.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital JacobiEvolution.Coupled Set

private theorem standards {p q : Snapshot} (a : Pair p (1/216) (1/2))
    (b : Pair q (1/1728) (3/4)) :
    slope q < slope p ∧ estimate p = estimate q ∧ size p = 4 := by
  rw [estimate,estimate,size,a.1,a.2,b.1,b.2]
  norm_num [areaLimit]

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G) {i j k : E}

theorem third_clock (n : G.Dominant)
    (a : Pair (P i) (1/216) (1/2)) (b : Pair (P j) (1/1728) (3/4))
    (c : intercept (P k) = 5/6) :
    G.area = 16*π ∧ f.x i = 36 ∧ f.x j = 144 ∧ f.x k = 324 ∧
    slope (P k) = 1/5832 ∧ f.signal i = 3/7 ∧ f.signal j = 1/7 ∧
    f.signal k = 3/43 ∧ Cap (f.sees k) (3/43) := by
  obtain ⟨s,e,h⟩ := standards a b
  obtain ⟨_,x,u,_⟩ := f.every_orbit n s e i
  obtain ⟨_,y,v,_⟩ := f.every_orbit n s e j
  obtain ⟨t,z,w,r⟩ := f.every_orbit n s e k
  rw [a.1,a.2] at x
  rw [b.1,b.2] at y
  rw [c,h] at t
  rw [c,t] at z
  rw [a.2] at u
  rw [b.2] at v
  rw [c] at w r
  norm_num [orbiting] at x y z t u v w r
  exact ⟨f.example_area n a.1 a.2 b.1 b.2,x,y,z,t,u,v,w,r⟩

end Fits

/-- Positive tolerances and a common witness for both forecasts. -/
theorem three_realized :
    ∃ (E : Type) (P : E → Snapshot) (f : Fits P vacuum) (i j k : E)
      (x : Reading Forty.first.mid) (y : Reading Forty.second.mid),
      Pair (P i) (1/216) (1/2) ∧ Pair (P j) (1/1728) (3/4) ∧
      intercept (P k) = 5/6 ∧ slope (P k) = 1/5832 ∧ f.signal k = 3/43 ∧
      0 < x.ε ∧ 0 < y.ε ∧ x.Matches (P i) ∧ y.Matches (P j) := by
  obtain ⟨P,f,_,loc,_⟩ := vacuum.survey
  let i : Ioi vacuum.p := ⟨36,by norm_num [vacuum]⟩
  let j : Ioi vacuum.p := ⟨144,by norm_num [vacuum]⟩
  let k : Ioi vacuum.p := ⟨324,by norm_num [vacuum]⟩
  have a : Pair (P i) (1/216) (1/2) := by
    rw [Pair,f.slope_eq,f.intercept_eq,loc]
    norm_num [i,Exterior.Q,vacuum]
  have b : Pair (P j) (1/1728) (3/4) := by
    rw [Pair,f.slope_eq,f.intercept_eq,loc]
    norm_num [j,Exterior.Q,vacuum]
  have c : intercept (P k) = 5/6 := by
    rw [f.intercept_eq,loc]
    norm_num [k,Exterior.Q,vacuum]
  obtain ⟨_,d⟩ := f.seen i
  obtain ⟨_,e⟩ := f.seen j
  have l := d.positive_precision (f.good i) (by norm_num [Forty.err] : 0 < Forty.err)
  have m := e.positive_precision (f.good j) (by norm_num [Forty.err] : 0 < Forty.err)
  rw [a.1,a.2] at l
  rw [b.1,b.2] at m
  obtain ⟨x,xp,_,xh⟩ := l
  obtain ⟨y,yp,_,yh⟩ := m
  have t := f.third_clock vacuum_dominant a b c
  exact ⟨_,P,f,i,j,k,x,y,a,b,c,t.2.2.2.2.1,t.2.2.2.2.2.2.2.1,xp,yp,xh,yh⟩

end
end Theory.EventGeometry.Spherical
