import math.EinsteinNormal
import math.EinsteinProfiles

/-!
# Realizing the free second and third derivatives

First make a polynomial for each matrix entry. Products with coordinate
functions let us read its first three derivatives at the origin without
an expansion into hundreds of summands. A later construction will keep
the metric invertible everywhere.
-/
namespace Theory.EinsteinGeometry.Realization
noncomputable section
open Curvature Lovelock
open AntiDeSitter (coord coord_deriv)

abbrev F := ↥(SmoothFn 4)
abbrev D := smoothD 4
abbrev atZero : F →ₐ[ℝ] ℝ := point 0
abbrev scalar : ℝ →+* F := algebraMap ℝ F

theorem value_scalar (a : ℝ) : atZero (scalar a) = a := rfl

def radial (f : Idx → F) := ∑ i, coord i * f i

theorem radial_origin (f : Idx → F) : atZero (radial f) = 0 := by
  have e (i : Idx) : atZero (coord i) = 0 := rfl
  simp [radial,map_sum,e]

theorem radial_deriv (f : Idx → F) (i : Idx) :
    D i (radial f) = f i + radial (fun j => D i (f j)) := by
  simp [D,radial,map_sum,Derivation.leibniz,coord_deriv,mul_ite,Finset.sum_add_distrib,add_comm]

theorem radial_first (f : Idx → F) (i : Idx) :
    atZero (D i (radial f)) = atZero (f i) := by
  rw [radial_deriv,map_add,radial_origin,add_zero]

theorem radial_second (f : Idx → F) (i j : Idx) :
    atZero (D i (D j (radial f))) = atZero (D i (f j)) + atZero (D j (f i)) := by
  rw [radial_deriv,map_add,map_add,radial_first]

theorem radial_third (f : Idx → F) (i j k : Idx) :
    atZero (D i (D j (D k (radial f)))) =
    atZero (D i (D j (f k))) + (atZero (D i (D k (f j))) + atZero (D j (D k (f i)))) := by
  rw [radial_deriv,map_add,map_add,map_add,radial_second]

variable (q : Lovelock.Jet) (r : Idx → Lovelock.Jet)

def piece (a b i j : Idx) : F :=
  scalar (q.val a b i j / 2) + radial fun k => scalar ((r k).val a b i j / 6)

def polynomial (a b : Idx) := radial fun i => radial (piece q r a b i)

theorem zero_jet (a b : Idx) : atZero (polynomial q r a b) = 0 := radial_origin _

theorem first_jet (a b i : Idx) : atZero (D i (polynomial q r a b)) = 0 := by
  rw [polynomial,radial_first,radial_origin]

theorem second_jet (a b i j : Idx) :
    atZero (D i (D j (polynomial q r a b))) = q.val a b i j := by
  rw [polynomial,radial_second,radial_first,radial_first]
  simp only [piece,map_add,radial_origin,value_scalar,q.property.2 a b j i]
  ring

theorem piece_deriv (a b i j k : Idx) :
    atZero (D k (piece q r a b i j)) = (r k).val a b i j / 6 := by
  rw [piece,map_add,Derivation.map_algebraMap,zero_add,radial_first,value_scalar]

theorem third_jet (hr : Third r) (a b i j k : Idx) :
    atZero (D k (D i (D j (polynomial q r a b)))) = (r k).val a b i j := by
  have p (u v w : Idx) : (r u).val a b v w = (r u).val a b w v :=
    (r u).property.2 _ _ _ _
  rw [polynomial,radial_third]
  simp only [radial_second,piece_deriv]
  rw [p i j k,hr j a b k i]
  simp only [p k j i,p i k j,hr i a b j k,hr j a b i k]
  ring

end
end Theory.EinsteinGeometry.Realization
