import math.SchrodingerDomain

/-!
# Evolution diagonal in a countable Hilbert basis

Identify square-summable coefficients with L² for counting measure.
This gives the full operator graph and the unitary phase action in
coordinates, including for unbounded sequences of eigenvalues.
-/
namespace Theory.DiscreteEvolution
open MeasureTheory SchrodingerMath Stone
open scoped InnerProductSpace
noncomputable section

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

abbrev Seq (ι : Type*) := lp (fun _ : ι => ℂ) 2
abbrev Space (ι : Type*) [MeasurableSpace ι] := Lp ℂ 2 (Measure.count : Measure ι)

theorem mem {x : ι → ℂ} : Memℓp x 2 ↔ MemLp x 2 Measure.count := by
  rw [memℓp_gen_iff (by norm_num),memLp_two_iff_integrable_sq_norm
    (measurable_of_countable x).aestronglyMeasurable,integrable_count_iff]
  simp

def toCount (x : Seq ι) : Space ι := (mem.mp (lp.memℓp x)).toLp _

theorem coe_count (x : Seq ι) : ⇑(toCount x) = ⇑x :=
  funext ((Measure.ae_count_iff (p := fun i => toCount x i = x i)).mp (mem.mp (lp.memℓp x)).coeFn_toLp)

def count : Seq ι ≃ₗᵢ[ℂ] Space ι where
  toFun := toCount
  map_add' x y := by
    apply Lp.ext
    rw [coe_count,FunLike.coe_add,← coe_count x,← coe_count y]
    exact (Lp.coeFn_add _ _).symm
  map_smul' c x := by
    apply Lp.ext
    rw [coe_count,FunLike.coe_smul,← coe_count x]
    exact (Lp.coeFn_smul _ _).symm
  invFun y := ⟨⇑y,mem.mpr (Lp.memLp y)⟩
  left_inv x := lp.ext (coe_count x)
  right_inv y := Lp.ext (Filter.Eventually.of_forall fun i => congrFun (coe_count _) i)
  norm_map' x := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) x,L2.inner_def,
      integral_countable (L2.integrable_inner (𝕜 := ℂ) _ _),lp.inner_eq_tsum]
    simp [coe_count,Measure.real]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (r : ι → ℝ)

def coordinates := b.repr.trans count

theorem apply_coordinates (x : E) (i : ι) :
    coordinates b x i = ⟪b i,x⟫_ℂ := by
  exact (congrFun (coe_count (b.repr x)) i).trans (b.repr_apply_apply x i)

def flow : Stone.Flow E := Multiplier.flow (coordinates b) (measurable_of_countable r)

theorem graph (x y : E) : (x,y) ∈ (generator (flow b r)).graph ↔
    ∀ i, ⟪b i,y⟫_ℂ = (r i:ℂ) * ⟪b i,x⟫_ℂ := by
  simp only [flow,Multiplier.graph,Filter.EventuallyEq,Measure.ae_count_iff,
    apply_coordinates]

theorem evolution (t : ℝ) (x : E) (i : ι) :
    ⟪b i,(flow b r).U t x⟫_ℂ = Multiplier.phase (r i) t * ⟪b i,x⟫_ℂ := by
  rw [← apply_coordinates,← apply_coordinates]
  exact Measure.ae_count_iff.mp (Multiplier.formula (coordinates b)
    (measurable_of_countable r) t x) i

end
end Theory.DiscreteEvolution
