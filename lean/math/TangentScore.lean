import math.SphereVariation

/-!
# Tangent tests for all finite Bell matrices

At a maximizing vector configuration, the second variation is
nonpositive for every assignment of tangent vectors. Summing over a
frame with total squared length one at each point bounds the absolute
score of its kernel by the vector maximum. This gives the variational
step of the order-three harmonic argument.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section

variable {m n : ℕ} {a : Fin m → Dir} {b : Fin n → Dir} {F : Table m n →ₗ[ℝ] ℝ}

def Best (F : Table m n →ₗ[ℝ] ℝ) (a : Fin m → Dir) (b : Fin n → Dir) :=
  ∀ x y, F (dots x y) ≤ F (dots a b)

theorem variation (h : Best F a b) {u : Fin m → Vec} {v : Fin n → Vec}
    (hu : ∀ i, orth (a i) (u i)) (hv : ∀ j, orth (b j) (v j)) :
    F (fun i j => bend (a i) (b j) (u i) (v j)) ≤ 0 := by
  let A := fun t i => ray (a i) (u i) (hu i) t
  let B := fun t j => ray (b j) (v j) (hv j) t
  let R := fun t i j => bend (a i) (b j) (u i) (v j)/(den (u i) t*den (v j) t)
  have c : Continuous R := continuous_pi fun i => continuous_pi fun j =>
    continuous_const.div (by unfold den; fun_prop)
      (fun t => (mul_pos (positive _ t) (positive _ t)).ne')
  have e (t : ℝ) :
      dots (A t) (B t) + dots (A (-t)) (B (-t)) - (2:ℝ) • dots a b =
        (4*t^2) • R t := by
    ext i j
    exact central (a i) (b j) (u i) (v j) (hu i) (hv j) t
  have top (t : ℝ) (ht : 0 < t) : F (R t) ≤ 0 := by
    have j := congrArg F (e t)
    rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at j
    apply nonpos_of_mul_nonpos_right _ (show 0 < 4*t^2 by positivity)
    linarith only [j,h (A t) (B t),h (A (-t)) (B (-t))]
  have g : F (R 0) ≤ 0 :=
    le_of_tendsto ((F.continuous_of_finiteDimensional.comp c).continuousWithinAt
      (s:=Set.Ioi 0) (x:=0)) (eventually_mem_nhdsWithin.mono top)
  simpa [R,den] using g

variable {ι : Type*} [Fintype ι]

theorem upper (h : Best F a b) (u : ι → Dir → Vec)
    (v : ι → Dir → Vec) (hu : ∀ k x, orth x (u k x)) (hv : ∀ k x, orth x (v k x))
    (pu : ∀ x, ∑ k, sq (u k x) = 1) (pv : ∀ x, ∑ k, sq (v k x) = 1) :
    F (fun i j => ∑ k, dp (u k (a i)) (v k (b j))) ≤ F (dots a b) := by
  let R := fun k i j => bend (a i) (b j) (u k (a i)) (v k (b j))
  let D := fun i j => ∑ k, dp (u k (a i)) (v k (b j))
  have eq : ∑ k, R k = (2:ℝ) • D - (2:ℝ) • dots a b := by
    ext i j
    simp only [R,D,Finset.sum_apply,bend,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,pu,pv,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [one_add_one_eq_two]
    rfl
  have nonpos : F (∑ k, R k) ≤ 0 := by
    rw [map_sum]
    exact Finset.sum_nonpos fun k _ => variation h
      (u:=fun i => u k (a i)) (v:=fun j => v k (b j)) (fun i => hu k _) (fun j => hv k _)
  rw [eq,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at nonpos
  change F D ≤ _
  linarith

theorem frame (h : Best F a b) (u : ι → Dir → Vec)
    (hu : ∀ k x, orth x (u k x)) (p : ∀ x, ∑ k, sq (u k x) = 1) :
    |F (fun i j => ∑ k, dp (u k (a i)) (u k (b j)))| ≤ F (dots a b) := by
  refine abs_le.mpr ⟨?_,upper h u u hu hu p p⟩
  have hn (k : ι) (x : Dir) : orth x (-u k x) := by
    simpa [orth,dp,Finset.sum_neg_distrib] using hu k x
  have pn (x : Dir) : ∑ k, sq (-u k x) = 1 := by simpa [sq,dp] using p x
  have ub := upper h (fun k x => -u k x) u hn hu pn p
  have eq : (fun i j => ∑ k, dp (-u k (a i)) (u k (b j))) =
      -(fun i j => ∑ k, dp (u k (a i)) (u k (b j))) := by
    ext i j
    simp [dp,Finset.sum_neg_distrib]
  rw [eq,map_neg] at ub
  exact neg_le.mp ub

end
end Theory.TangentScore
