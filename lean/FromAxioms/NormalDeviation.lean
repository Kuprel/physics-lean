import FromAxioms.TimelikeFocusing

/-! # Timelike normal deviation

Work in an orthonormal tetrad parallel along a geodesic. Its first
column is the four-velocity. Spatial indices run through the three
remaining columns. Curvature has the convention R(X,u)u, with
R(X,u) = ∇_X ∇_u - ∇_u ∇_X for commuting fields.
-/
namespace FromAxioms.NormalDeviation
open Matrix Horizon Raychaudhuri TimelikeFocusing
open scoped Matrix.Norms.Operator
noncomputable section

abbrev Vec := Fin 4 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Frame := Matrix (Fin 4) (Fin 4) ℝ
def time (M : Frame) : Vec := fun μ => M μ 0
def space (M : Frame) (i : Fin 3) : Vec := fun μ => M μ i.succ
def normal (R : Tensor) (M : Frame) : Mat :=
  of fun i j => tidalPair R (time M) (space M i) (space M j)

theorem complete (M : Frame) (h : Mᵀ * eta * M = eta) (μ ρ : Fin 4) :
    eta μ ρ = -(time M μ * time M ρ) +
      ∑ i, space M i μ * space M i ρ := by
  have hleft : (eta * Mᵀ * eta) * M = 1 := by
    rw [Matrix.mul_assoc eta, Matrix.mul_assoc eta, h, eta_mul_eta]
  have hright : M * (eta * Mᵀ * eta) = 1 := mul_eq_one_comm.mp hleft
  have he : M * eta * Mᵀ = eta := by
    calc M * eta * Mᵀ = M * eta * Mᵀ * (eta * eta) := by rw [eta_mul_eta, Matrix.mul_one]
         _ = (M * (eta * Mᵀ * eta)) * eta := by simp only [Matrix.mul_assoc]
         _ = eta := by rw [hright, Matrix.one_mul]
  conv_lhs => rw [← he]
  simp [eta, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, time, space]
  ring

theorem trace_ricci (R : Tensor) (M : Frame) (h : Mᵀ * eta * M = eta)
    (ha : ∀ a b c d, R b a c d = -R a b c d) :
    (normal R M).trace = quad (ricciOf R) (time M) := by
  let u := time M
  have hq : quad (ricciOf R) u = ∑ μ, ∑ ρ, eta μ ρ * tidalForm R u μ ρ := by
    simp only [quad, ricciOf, tidalForm, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_four]
    ring
  have hs : ∑ μ, ∑ ρ, eta μ ρ * tidalForm R u μ ρ =
      -tidalPair R u u u + ∑ i, tidalPair R u (space M i) (space M i) := by
    simp only [complete M h, tidalPair, add_mul, neg_mul, Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, u]
    simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
  rw [hq, hs, tidalPair_left R ha, neg_zero, zero_add]
  rfl

/-- The connection on fields is supplied by the spacetime. We need only
its value on commuting geodesic variations and the derivative rule in a
parallel frame. The curvature hypothesis concerns the connection commutator.
The second derivative of the separation matrix is a conclusion. -/
theorem deviation {Field : Type*} [AddCommGroup Field]
    (D : Field → Field → Field) (u : Field) (X : Fin 3 → Field)
    (coord : Field → ℝ → Fin 3 → ℝ) (R : ℝ → Tensor) (M : ℝ → Frame)
    (t : ℝ) (zero : ∀ v, D v 0 = 0) (geodesic : D u u = 0)
    (commute : ∀ j, D u (X j) = D (X j) u)
    (parallel : ∀ Y i, HasDerivAt (fun s => coord Y s i) (coord (D u Y) t i) t)
    (sub : ∀ Y Z i, coord (Y - Z) t i = coord Y t i - coord Z t i)
    (curvature : ∀ i j, coord (D (X j) (D u u) - D u (D (X j) u)) t i =
      tidalPair (R t) (time (M t)) (space (M t) i)
        (fun ρ => ∑ b, space (M t) b ρ * coord (X j) t b)) :
    Deviation (fun s => of fun i j => coord (X j) s i)
      (fun s => of fun i j => coord (D u (X j)) s i)
      (fun s => normal (R s) (M s)) t := by
  constructor
  · rw [hasDerivAt_matrix_iff]
    exact fun i j => parallel (X j) i
  rw [hasDerivAt_matrix_iff]
  intro i j
  have h := curvature i j
  have hz : coord 0 t i = 0 := by simpa using sub 0 0 i
  rw [geodesic, zero, ← commute, sub, hz, zero_sub] at h
  have sum : tidalPair (R t) (time (M t)) (space (M t) i)
      (fun ρ => ∑ b, space (M t) b ρ * coord (X j) t b) =
      ∑ b, normal (R t) (M t) i b * coord (X j) t b := by
    simp only [normal, Matrix.of_apply, tidalPair, Fin.sum_univ_three,
      mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    all_goals
      simp only [mul_assoc, mul_comm (coord (X j) t _)]
  rw [sum] at h
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply, ← h, neg_neg]
  exact parallel (D u (X j)) i
end
end FromAxioms.NormalDeviation
