import FromAxioms.QuarticLattice

/-!
# The free covariance as a Green function on the growing two-torus

Use the discrete weak equation with three tests. The negative part
gives positivity, the constant gives the exact total mass, and a
bounded increasing rational function controls the energy at high levels.
-/
namespace FromAxioms.MassiveGreen
open QuarticLattice Matrix Finset
noncomputable section

abbrev Bond (n : ℕ) := Site n × Fin 2
variable {n : ℕ} {m : ℝ}

def nextSite (e : Bond n) := neighbor e.1 e.2
def diff (u : Site n → ℝ) (e : Bond n) := u (nextSite e) - u e.1
def green (m : ℝ) (j : Site n) := (precision n m)⁻¹.col j

theorem gradient_eq (u : Site n → ℝ) : QuarticLattice.gradient n *ᵥ u = diff u := by
  ext1 e
  simp [mulVec,dotProduct,QuarticLattice.gradient,sub_mul,ite_mul,Finset.sum_sub_distrib,
    diff,nextSite]

theorem weak (hm : 0 < m) (j : Site n) (f : Site n → ℝ) :
    (m * spacing n)^2 * (∑ i, f i * green m j i) +
      (∑ e, diff f e * diff (green m j) e) = f j := by
  have e : precision n m *ᵥ green m j = Pi.single j 1 := by
    rw [green,← mulVec_single_one,mulVec_mulVec,mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (positive n hm).det_pos.ne'),one_mulVec]
  have p := congrArg (fun z => f ⬝ᵥ z) e
  rw [precision,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial,vecMul_transpose,
    gradient_eq,gradient_eq,dotProduct_single_one] at p
  exact p

theorem spacing_pos (n : ℕ) : 0 < spacing n := by unfold spacing; positivity

theorem nonneg (hm : 0 < m) (j i : Site n) : 0 ≤ green m j i := by
  let u := green m j
  let f := fun k => min (u k) 0
  have p (k) : 0 ≤ f k * u k := by
    unfold f
    rcases le_total (u k) 0 with h|h
    · rw [min_eq_left h]; exact mul_self_nonneg _
    · rw [min_eq_right h,zero_mul]
  have q (e : Bond n) : 0 ≤ diff f e * diff u e := by
    unfold diff f
    rcases le_total (u e.1) (u (nextSite e)) with h|h
    · exact mul_nonneg (sub_nonneg.mpr (min_le_min_right _ h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (min_le_min_right _ h))
        (sub_nonpos.mpr h)
  by_contra! bad
  have r : 0 < f i * u i := by
    rw [show f i = u i from min_eq_left bad.le]
    exact mul_pos_of_neg_of_neg bad bad
  have z := add_pos_of_pos_of_nonneg (mul_pos (pow_pos (mul_pos hm (spacing_pos n)) 2)
    (sum_pos' (fun k _ => p k) ⟨i,mem_univ _,r⟩)) (sum_nonneg (s := univ) (fun e _ => q e))
  exact (not_lt_of_ge (min_le_right (u j) 0)) (z.trans_eq (weak hm j f))

theorem mass (hm : 0 < m) (j : Site n) :
    (m * spacing n)^2 * ∑ i, green m j i = 1 := by
  simpa [diff] using weak hm j (fun _ => 1)

def trunc (K x : ℝ) := x / (K+x)
def energy (K x y : ℝ) := (trunc K x - trunc K y)*(x-y)

theorem energy_eq {K x y : ℝ} (hk : 0 < K) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    energy K x y = K * (x-y)^2 / ((K+x)*(K+y)) := by
  unfold energy trunc
  field_simp
  ring

theorem energy_nonneg {K x y : ℝ} (hk : 0 < K) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ energy K x y := by rw [energy_eq hk hx hy]; positivity

theorem dissipation (hm : 0 < m) (j : Site n) {K : ℝ} (hk : 0 < K) :
    (∑ e : Bond n, energy K (green m j (nextSite e)) (green m j e.1)) ≤ 1 := by
  have a := weak hm j (fun i => trunc K (green m j i))
  have h := nonneg hm j
  have p : 0 ≤ (m * spacing n)^2 * (∑ i, trunc K (green m j i) * green m j i) := by
    refine mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => ?_)
    unfold trunc
    have := h i
    positivity
  have l : trunc K (green m j j) ≤ 1 :=
    (div_le_one (add_pos_of_pos_of_nonneg hk (h j))).mpr (le_add_of_nonneg_left hk.le)
  exact (le_add_of_nonneg_left p).trans (a.le.trans l)

end
end FromAxioms.MassiveGreen
