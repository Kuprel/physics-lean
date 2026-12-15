import FromAxioms.EinsteinChange

/-!
# Smooth changes of coordinates

A smooth map with a smooth inverse supplies the overlap data. Only a left
inverse is used. The coordinate chain rule follows by expanding the
Fréchet derivative in the coordinate basis, as for a family of geodesics.
-/

namespace FromAxioms.SmoothCoordinates
noncomputable section
open Matrix Curvature CoordinateChange
open scoped ContDiff

variable {n : ℕ}

abbrev Coordinates (n : ℕ) := Fin n → ↥(SmoothFn n)

def point (X : Coordinates n) (u : Fin n → ℝ) : Fin n → ℝ := fun i => (X i).val u

def pull (X : Coordinates n) : SmoothFn n →ₐ[ℝ] SmoothFn n where
  toFun f := ⟨f.val ∘ point X, (smooth_contDiff f).comp
    (contDiff_pi.mpr fun i => smooth_contDiff (X i))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem chain (X : Coordinates n) (c : Fin n) (f : SmoothFn n) :
    smoothD n c (pull X f) =
      ∑ i, jac (smoothD n) X i c * pull X (smoothD n i f) := by
  apply Subtype.ext
  funext u
  have hd : DifferentiableAt ℝ (point X) u :=
    differentiableAt_pi.mpr fun i => smooth_differentiable (X i) u
  let v := fderiv ℝ (point X) u (Pi.single c 1)
  have hv (i : Fin n) : v i = (jac (smoothD n) X i c).val u := by
    unfold v point
    rw [fderiv_pi (fun i => smooth_differentiable (X i) u)]
    rfl
  have hs : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ (f.val ∘ point X) u (Pi.single c 1) = _
  rw [fderiv_comp u (smooth_differentiable f _) hd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f.val (point X u) v =
    (SmoothFn n).val (∑ i, jac (smoothD n) X i c * pull X (smoothD n i f)) u
  conv_lhs => rw [hs, map_sum]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, smul_eq_mul, hv]
  rfl

variable (X Y : Coordinates n) (h : Function.LeftInverse (point Y) (point X))

include h in
theorem inverse :
    jac (smoothD n) X * (pull X).mapMatrix (jac (smoothD n) Y) = 1 := by
  apply mul_eq_one_comm.mp
  apply Matrix.ext
  intro i c
  have e : (pull X (Y i)).val = ⇑(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) :=
    funext fun u => congrFun (h u) i
  rw [Matrix.mul_apply]
  have w := chain X c (Y i)
  simp_rw [mul_comm (jac (smoothD n) X _ c)] at w
  change (∑ j, pull X (smoothD n j (Y i)) * jac (smoothD n) X j c) = _
  rw [← w]
  apply Subtype.ext
  funext u
  rw [smoothD_apply, e, ContinuousLinearMap.fderiv, Matrix.one_apply]
  by_cases he : i = c
  · subst i; simp
  simp [he]

def overlap : Overlap (smoothD n) (smoothD n) where
  pull := pull X
  x := X
  K := (pull X).mapMatrix (jac (smoothD n) Y)
  inv := inverse X Y h
  commute := smoothD_commuting n
  chain := chain X

theorem einstein_in_coordinates {g k : Mat n (SmoothFn n)} (hg : gᵀ = g) (hi : g * k = 1) :
    let C := overlap X Y h
    einstein (smoothD n) (leviCivita (smoothD n) (C.low g) (C.high k)) (C.low g) (C.high k) =
      C.low (einstein (smoothD n) (leviCivita (smoothD n) g k) g k) :=
  (overlap X Y h).metric_einstein hg hi

theorem conserved_in_coordinates {g k : Mat n (SmoothFn n)} (hg : gᵀ = g) (hi : g * k = 1)
    (d : Fin n) :
    let C := overlap X Y h
    divergence (smoothD n) (leviCivita (smoothD n) (C.low g) (C.high k)) (C.high k)
      (C.low (einstein (smoothD n) (leviCivita (smoothD n) g k) g k)) d = 0 :=
  (overlap X Y h).conserved hg hi d

end
end FromAxioms.SmoothCoordinates
