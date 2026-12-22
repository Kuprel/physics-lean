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

end
end Theory.EventGeometry.Spherical
