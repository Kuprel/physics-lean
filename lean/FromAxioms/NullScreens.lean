import FromAxioms.MetricMotion

/-!
# From a null normal cut to screen deviation

For a stationary family with null velocity the longitudinal reading of
each connecting vector is constant. Impose orthogonality just at the
initial cut. A calibrated dual frame then yields the transverse decomposition
used in the Jacobi projection. No later orthogonality or separation law
is assumed.
-/
namespace FromAxioms.NullScreens
open Matrix GeodesicVariation RayScreens MetricMotion Curvature
noncomputable section
variable (X : Vec 4) (g gi : ChartMatrix 4) (Γ : Connection)

def pair (Y Z : Vec 4) := Y ⬝ᵥ (g.map (pull X) *ᵥ Z)

theorem symmetric (hg : gᵀ = g) (Y Z : Vec 4) :
    pair X g Y Z = pair X g Z Y := by
  unfold pair
  rw [dotProduct_mulVec, ← mulVec_transpose, ← transpose_map, hg, dotProduct_comm]

theorem metric_rule (hc : Compatible (smoothD 4) Γ g) (i : Fin 3) (Y Z : Vec 4) :
    D i (pair X g Y Z) = pair X g (nabla X Γ i Y) Z + pair X g Y (nabla X Γ i Z) := by
  have hd : dMat (D i) (g.map (pull X)) =
      (omega X Γ i)ᵀ * g.map (pull X) + g.map (pull X) * omega X Γ i := by
    have he : dMat (D i) (g.map (pull X)) =
        ∑ a, diff i X a • (dMat (smoothD 4 a) g).map (pull X) := by
      apply Matrix.ext
      intro a b
      simpa only [dMat_apply, Matrix.map_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul] using chain X i (g a b)
    rw [he]
    unfold Compatible at hc
    simp only [hc, omega, Matrix.transpose_sum, transpose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.map_add _ (map_add _), Matrix.map_mul, transpose_map,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
  have prod (U V : Vec 4) : D i (U ⬝ᵥ V) = U ⬝ᵥ diff i V + diff i U ⬝ᵥ V := by
    simp only [diff, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold pair nabla
  rw [prod, diff_mulVec, hd, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [dotProduct_mulVec Y (omega X Γ i)ᵀ, vecMul_transpose]
  abel

theorem orthogonal (hg : gᵀ = g) (hi : g * gi = 1) (h : Stationary X g)
    (null : pair X g (diff 0 X) (diff 0 X) = 0) (b : Fin 2)
    (cut : atParam (axis 0) (pair X g (separation X b) (diff 0 X)) = 0) (t : ℝ) :
    atParam (axis t) (pair X g (separation X b) (diff 0 X)) = 0 := by
  let C := leviCivita (smoothD 4) g gi
  have hc := leviCivita_compatible (smoothD 4) g gi hg hi
  have ht := leviCivita_torsion_free (smoothD 4) g gi hg
  have hp := metric_rule X g C hc b.succ (diff 0 X) (diff 0 X)
  rw [null, map_zero, symmetric X g hg (diff 0 X), ← two_smul ℝ] at hp
  have hz := hp.symm
  rw [smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)] at hz
  have hd := metric_rule X g C hc 0 (separation X b) (diff 0 X)
  rw [separation, interchange X C ht, hz, free_motion X g gi hg hi h] at hd
  simp only [pair, mulVec_zero, dotProduct_zero, add_zero] at hd
  have hpath := path_constant 0 _ hd t
  simp only [path, zero_add] at hpath
  exact hpath.trans cut


/-- The columns are the ray, a complementary vector, and the two
screen directions. Require the rows to be their duals. The normalization
here is k·l = +1. The extra row and column do not enter any observation. -/
def calibrated (P E : Frame) (t : ℝ) : Prop :=
  ∃ l w : Event,
    (Matrix.of fun i j => ![w, coords (momentum X g) (axis t),
      coords (P 0) (axis t), coords (P 1) (axis t)] i j) *
    (Matrix.of fun j i => ![k X t, l, e E t 0, e E t 1] i j) =
    (1 : Matrix (Fin 4) (Fin 4) ℝ)

theorem screen (hg : gᵀ = g) (hi : g * gi = 1) (h : Stationary X g)
    (null : pair X g (diff 0 X) (diff 0 X) = 0)
    (cut : ∀ b, atParam (axis 0) (pair X g (separation X b) (diff 0 X)) = 0)
    (P E : Frame) (t : ℝ) (hc : calibrated X g P E t)
    (dual : ∀ a, P a = E a ᵥ* g.map (pull X))
    (tr : Transport X (leviCivita (smoothD 4) g gi) P t) :
    ScreenAt X (leviCivita (smoothD 4) g gi) P E g t := by
  refine ⟨dual,tr,?_⟩
  intro b
  obtain ⟨l,w,hm⟩ := hc
  let Y := coords (separation X b) (axis t)
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j i =>
    ![k X t,l,e E t 0,e E t 1] i j
  let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    ![w,coords (momentum X g) (axis t),coords (P 0) (axis t),coords (P 1) (axis t)] i j
  have hread (A : Vec 4) : coords A (axis t) ⬝ᵥ Y =
      atParam (axis t) (A ⬝ᵥ separation X b) := by
    simp only [dotProduct, map_sum, map_mul]
    rfl
  have h₁ : (F *ᵥ Y) 1 = 0 := by
    change coords (momentum X g) (axis t) ⬝ᵥ Y = 0
    rw [hread, dotProduct_comm]
    exact orthogonal X g gi hg hi h null b (cut b) t
  have h₂ : (F *ᵥ Y) 2 = J X P t 0 b := hread (P 0)
  have h₃ : (F *ᵥ Y) 3 = J X P t 1 b := hread (P 1)
  have recov : M *ᵥ (F *ᵥ Y) = Y := by
    rw [mulVec_mulVec, show M * F = 1 from mul_eq_one_comm.mp hm, one_mulVec]
  refine ⟨(F *ᵥ Y) 0, ?_⟩
  change Y = _
  conv_lhs => rw [← recov]
  funext i
  rw [mulVec_apply, dotProduct, Fin.sum_univ_four, h₁, h₂, h₃, Fin.sum_univ_two]
  change _ = J X P t 0 b * e E t 0 i + J X P t 1 b * e E t 1 i + (F *ᵥ Y) 0 * k X t i
  change k X t i * (F *ᵥ Y) 0 + l i * 0 + e E t 0 i * J X P t 0 b +
    e E t 1 i * J X P t 1 b = _
  ring

theorem deviation_from_cut (hg : gᵀ = g) (hi : g * gi = 1) (h : Stationary X g)
    (null : ∀ u : Param, u 0 = 0 → atParam u (pair X g (diff 0 X) (diff 0 X)) = 0)
    (cut : ∀ b, atParam (axis 0) (pair X g (separation X b) (diff 0 X)) = 0)
    (P E : Frame) (t : ℝ) (hc : calibrated X g P E t)
    (dual : ∀ a, P a = E a ᵥ* g.map (pull X))
    (tr : Transport X (leviCivita (smoothD 4) g gi) P t) :
    Raychaudhuri.Deviation (J X P) (V X (leviCivita (smoothD 4) g gi) P)
      (K X (leviCivita (smoothD 4) g gi) E g) t := by
  have hn : pair X g (diff 0 X) (diff 0 X) = 0 := by
    apply Subtype.ext
    funext u
    let v := u - axis (u 0)
    have h₀ : v 0 = 0 := by simp [v, axis]
    have he := squared_speed X g gi hg hi h v (u 0)
    rw [path, path, show v + axis (u 0) = u from sub_add_cancel _ _,
      show axis 0 = 0 by simp [axis], add_zero] at he
    exact he.trans (null v h₀)
  exact free_deviation X g gi P E hg hi h t (screen X g gi hg hi h hn cut P E t hc dual tr)

end
end FromAxioms.NullScreens
