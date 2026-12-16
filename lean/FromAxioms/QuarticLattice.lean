import FromAxioms.QuarticResponse

/-!
# Massive Wick quartic fields on growing square tori

At step n the spacing is 1/(n+1), the physical side length n+1.
The quadratic form is a sum of squared forward differences on periodic
bonds plus m² times the discrete L² norm. Use its inverse as the free
covariance, including the diagonal used to Wick order the interaction.

Smear against the discrete massive operator applied to a profile f. The
free propagator then cancels the operator exactly. A unit plateau of f
keeps the first connected coefficient separated from zero as both
cutoffs move.
-/
namespace FromAxioms.QuarticLattice
open Matrix MeasureTheory ProbabilityTheory GaussianVertex QuarticGibbs QuarticResponse
open Filter Topology
noncomputable section

abbrev Axis (n : ℕ) := Fin ((n+1)*(n+1))
abbrev Site (n : ℕ) := Axis n × Axis n
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Site n)

def spacing (n : ℕ) := ((n:ℝ)+1)⁻¹

def neighbor {n : ℕ} (i : Site n) (d : Fin 2) : Site n :=
  if d = 0 then (i.1 + 1,i.2) else (i.1,i.2 + 1)

def gradient (n : ℕ) : Matrix (Site n × Fin 2) (Site n) ℝ :=
  Matrix.of fun e j => (if neighbor e.1 e.2 = j then 1 else 0) -
    (if e.1 = j then 1 else 0)

def precision (n : ℕ) (m : ℝ) : Matrix (Site n) (Site n) ℝ :=
  ((m * spacing n)^2) • (1 : Matrix (Site n) (Site n) ℝ) + (gradient n)ᴴ * gradient n

variable (n : ℕ) {m : ℝ}

theorem positive (hm : 0 < m) : (precision n m).PosDef :=
  (PosDef.one.smul (show 0 < (m * spacing n)^2 by unfold spacing; positivity)).add_posSemidef
    (posSemidef_conjTranspose_mul_self _)

def law (n : ℕ) (m : ℝ) : Measure (Space n) :=
  multivariateGaussian 0 (precision n m)⁻¹

instance (m : ℝ) : IsGaussian (law n m) := by unfold law; infer_instance

theorem centered (m : ℝ) : Centered (law n m) := by
  intro X
  have e := X.integral_comp_comm (IsGaussian.integrable_id (μ := law n m))
  simpa [id_def,law,integral_id_multivariateGaussian] using e

def grid (n : ℕ) (m : ℝ) : Grid (law n m) (Site n) where
  field := EuclideanSpace.proj
  w := fun _ => spacing n ^ 2
  nonneg := fun _ => sq_nonneg _

def probe (m : ℝ) (f : Site n → ℝ) : StrongDual ℝ (Space n) :=
  ∑ i, (f ᵥ* precision n m) i • EuclideanSpace.proj i

variable {n}

theorem propagator (hm : 0 < m) (f : Site n → ℝ) (j : Site n) :
    cov[probe n m f, (grid n m).field j; law n m] = f j := by
  let a := f ᵥ* precision n m
  let Y := (grid n m).field
  have h (i) : MemLp ⇑(Y i) 2 (law n m) :=
    IsGaussian.memLp_dual _ _ _ (by simp)
  have e : ⇑(probe n m f) = fun x => ∑ i, a i * Y i x := by
    ext1 x
    rw [probe,_root_.sum_apply]
    rfl
  have hp := positive n hm
  rw [e,covariance_fun_sum_left (X := fun i x => a i * Y i x)
    (fun i => (h i).const_mul _) (h j)]
  have c (i) : cov[Y i,Y j; law n m] = (precision n m)⁻¹ i j :=
    covariance_eval_multivariateGaussian hp.inv.posSemidef i j
  simp_rw [covariance_const_mul_left,c]
  change (f ᵥ* precision n m ᵥ* (precision n m)⁻¹) j = f j
  rw [vecMul_vecMul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),vecMul_one]

abbrev Block (n : ℕ) := Fin (n+1) × Fin (n+1)

def square (n : ℕ) : Block n ↪ Site n :=
  let h : n+1 ≤ (n+1)*(n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  let e : Fin (n+1) ↪ Axis n := ⟨Fin.castLE h, fun _ _ h => Fin.ext (congrArg (@Fin.val ((n+1)*(n+1))) h)⟩
  e.prodMap e

def Plateau (f : Site n → ℝ) : Prop := ∀ i, 1 ≤ f (square n i)

theorem overlap (hm : 0 < m) {f : Site n → ℝ} (hf : Plateau f) :
    1 ≤ (grid n m).overlap (probe n m f) := by
  rw [Grid.overlap]
  simp_rw [propagator hm]
  change 1 ≤ ∑ i, spacing n ^ 2 * f i^4
  calc
    1 = ∑ _i : Block n, spacing n ^ 2 := by
      simp [Block,spacing]
      field_simp
    _ ≤ ∑ i ∈ Finset.univ.map (square n), spacing n ^ 2 * f i^4 := by
      rw [Finset.sum_map]
      refine Finset.sum_le_sum fun i _ => ?_
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (hf i))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

def fourth (m : ℝ) (f : Site n → ℝ) := (grid n m).connected (probe n m f)

/-- No clustering hypothesis is needed for strict negativity on each fixed torus. -/
theorem finite (hm : 0 < m) {f : Site n → ℝ} (hf : Plateau f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), fourth m f t < 0 := by
  apply (grid n m).weak (probe n m f) (centered n m)
  let p : Block n := (0,0)
  refine ⟨square n p,?_,?_⟩
  · change 0 < spacing n ^ 2
    unfold spacing
    positivity
  · rw [propagator hm]
    exact (lt_of_lt_of_le zero_lt_one (hf p)).ne'

theorem uniform (hm : 0 < m) {f : Site n → ℝ} (hf : Plateau f)
    {t C R : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (small : 3*C*R^2*t ≤ 12)
    (hc : ∀ s ∈ Set.Icc 0 t, Cluster (grid n m) (probe n m f) s C R) :
    fourth m f t ≤ -12*t := by
  simpa only [mul_one,fourth] using margin (grid n m) (probe n m f) (centered n m) hC hR
    (overlap hm hf) ht (by simpa using small) hc

theorem remove_cutoffs :
    Tendsto spacing atTop (𝓝 0) ∧
      Tendsto (fun k => (Fintype.card (Axis k) : ℝ) * spacing k) atTop atTop := by
  have h : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  refine ⟨h.inv_tendsto_atTop, h.congr' (Eventually.of_forall fun k => ?_)⟩
  simp [Axis,spacing,mul_assoc]
  field_simp

end
end FromAxioms.QuarticLattice
