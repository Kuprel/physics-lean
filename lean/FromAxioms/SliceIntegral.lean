import FromAxioms.SliceMesh

/-!
# Disintegration of a spacetime field in the time variable

The identity holds against every element of the bulk algebra, so it
can be iterated inside any finite product of fields. Only compactness
in the time direction is required.
-/
namespace FromAxioms.SliceIntegral
open QuarticLattice StableTilt QuarticGibbs Finset Filter Topology MeasureTheory
open BulkDistribution (Plane Test coord point Φ)
open BulkState (algebra state)
open SmearFourth (Weak E)
open SliceSections (insert)
noncomputable section
variable {t : ℝ} (ht : Weak t)

def CompactTime (f : Test) : Prop := ∃ R : ℝ, 0 ≤ R ∧
  ∀ s : ℝ, R < |s| → ∀ x : ℝ, f (s,x) = 0

theorem compact {f : Test} (h : HasCompactSupport ⇑f) : CompactTime f := by
  obtain ⟨R,p⟩ := (show IsCompact (tsupport ⇑f) from h).isBounded.subset_closedBall (0:Plane)
  refine ⟨max R 0, le_max_right _ _,fun s b x => ?_⟩
  by_contra c
  have a := p (subset_tsupport ⇑f (show (s,x) ∈ Function.support ⇑f from c))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at a
  exact b.not_ge ((le_max_left _ _).trans (a.trans (le_max_left _ _)))

def value (a : algebra ht) (f : Test) (n : ℕ) (i : Axis n) :=
  E t (fun x : Space n => (spacing n * ∑ j, f (coord i, coord j) * x (i,j)) * a.val n x)

theorem split (a : algebra ht) (f : Test) (n : ℕ) :
    BulkState.eval ht (Φ ht f * a) n = ∑ i, spacing n * value ht a f n i := by
  let F (i : Axis n) (x : Space n) :=
    (spacing n * ∑ j, f (coord i, coord j) * x (i,j)) * a.val n x
  have o (i : Axis n) : Observable (law n 1) (F i) :=
    ((Observable.const _ (spacing n)).mul
      (Observable.sum (F := fun (j : Axis n) (x : Space n) => f (coord i, coord j) * x (i,j))
        fun j => (Observable.const (law n 1) (f (coord i, coord j))).mul (PolynomialGriffiths.Cone.coord 1 (i,j)).obs)).mul
          (BulkState.obs ht a n)
  have e (x : Space n) : (Φ ht f * a : algebra ht).val n x = ∑ i, spacing n * F i x := by
    change (BulkDistribution.smear ht f).val n x * a.val n x = _
    rw [BulkDistribution.read, PolynomialComparison.X, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [F, BulkDistribution.coeff, point, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [BulkState.eval, funext e]
  exact StableTilt.linear (grid n 1).stable ht.1.le (fun _ => spacing n) o

theorem integrable (a : algebra ht) {f : Test} (k : CompactTime f) :
    Integrable (fun s => state ht (insert ht f s * a)) volume := by
  obtain ⟨R,_,h⟩ := k
  refine (SliceSections.continuous_state ht a f).integrable_of_hasCompactSupport ?_
  apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
  intro s p
  have b : R < |s| := lt_of_not_ge (fun e => p (abs_le.mp e))
  rw [SliceSections.zero ht f s (h s b), zero_mul, map_zero]

theorem integral (a : algebra ht) {f : Test} (k : CompactTime f) :
    state ht (Φ ht f * a) = ∫ s, state ht (insert ht f s * a) := by
  obtain ⟨R,r,h⟩ := k
  have p (s : ℝ) (b : R < |s|) : state ht (insert ht f s * a) = 0 := by
    rw [SliceSections.zero ht f s (h s b), zero_mul, map_zero]
  have q (n : ℕ) (i : Axis n) (b : R < |coord i|) : value ht a f n i = 0 := by
    simp only [value, h _ b, zero_mul, sum_const_zero, mul_zero]
    exact HermiteResponse.const (grid n 1).stable ht.1.le 0
  have v := SliceMesh.perturb (F := value ht a f) r (SliceSections.continuous_state ht a f) p q
    (fun _ _ hi => SliceSections.converge ht f a hi)
  exact tendsto_nhds_unique (BulkState.tendsto ht (Φ ht f * a)) (v.congr fun n => (split ht a f n).symm)

end
end FromAxioms.SliceIntegral
