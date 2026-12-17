import FromAxioms.SliceField
import FromAxioms.SchwartzMoves

/-!
# Sections of spacetime tests

The temporal decay and the bound for the spatial profile are paid
for by a single fourth-order weight. A field insertion paired with
an arbitrary element of the state algebra has continuous sections.
-/
namespace FromAxioms.SliceSections
open QuarticLattice SliceMoments SliceField
open BulkDistribution (Test Plane coord weight wp size size_pos)
open BulkState (algebra state)
open SmearFourth (Weak E)
open Filter Topology
noncomputable section
variable {n : ℕ} {t : ℝ}

theorem point_bound (s : ℝ) (f : Test) (x : ℝ) :
    ‖(1+|x|)^2 * f (s,x)‖ ≤ weight s * size f := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have a := BulkDistribution.decay f (s,x)
  rw [mul_comm (weight s), mul_assoc, show weight x = ((1+|x|)^2)⁻¹ from rfl, le_inv_mul_iff₀ (by positivity)] at a
  exact a

def sectionAt (s : ℝ) : Test →ₗ[ℝ] Profile where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (1+|x|)^2 * f (s,x)) (by fun_prop) _ (point_bound s f)
  map_add' f g := by
    ext x
    change (1+|x|)^2 * (f (s,x) + g (s,x)) = _ * f (s,x) + _ * g (s,x)
    rw [mul_add]
  map_smul' a f := by
    ext x
    change (1+|x|)^2 * (a * f (s,x)) = a * ((1+|x|)^2 * f (s,x))
    ring

theorem apply (s : ℝ) (f : Test) (x : ℝ) :
    sectionAt s f x = (1+|x|)^2 * f (s,x) := rfl

theorem read (s : ℝ) (f : Test) (x : ℝ) : weight x * sectionAt s f x = f (s,x) := by
  rw [apply, weight, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem decay (s : ℝ) (f : Test) : ‖sectionAt s f‖ ≤ weight s * size f :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (point_bound s f)

theorem bound (s : ℝ) (f : Test) : ‖sectionAt s f‖ ≤ size f :=
  (decay s f).trans (mul_le_of_le_one_left (size_pos _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))))

theorem continuous_section (s : ℝ) : Continuous (sectionAt s) := by
  apply continuous_of_continuousAt_zero (sectionAt s)
  rw [ContinuousAt, map_zero, tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (bound s)
  simpa [size] using BulkDistribution.continuous_size.tendsto 0

theorem move (s : ℝ) (f : Test) :
    sectionAt 0 (SchwartzMoves.move (-s,0) f) = sectionAt s f := by
  ext x
  rw [apply,apply]
  change _ * f (0 - -s,x-0) = _
  simp

theorem joint : Continuous (fun p : ℝ × Test => sectionAt p.1 p.2) := by
  have c : Continuous (fun p : ℝ × Test => ((-p.1,(0:ℝ)),p.2)) := by fun_prop
  simpa only [Function.comp_def, move] using
    (continuous_section 0).comp (SchwartzMoves.joint.comp c)

theorem continuous_time (f : Test) : Continuous (fun s => sectionAt s f) :=
  joint.comp (continuous_id.prodMk continuous_const)

def samples (f : Test) (i : Times) : Samples := fun n => sample (sectionAt (coord (i n)) f) n

theorem all (f : Test) (i : Times) : All (size f) (samples f i) := by
  intro n j
  exact (bounded (sectionAt (coord (i n)) f) n j).trans
    (mul_le_mul_of_nonneg_left (bound _ _) (wp _).le)

variable (ht : Weak t)

def insert (f : Test) (s : ℝ) := field ht s (sectionAt s f)

theorem zero (f : Test) (s : ℝ) (h : ∀ x : ℝ, f (s,x) = 0) : insert ht f s = 0 := by
  have e : sectionAt s f = 0 := by ext x; rw [apply,h,mul_zero]; rfl
  rw [insert,e,map_zero]

theorem continuous_state (a : algebra ht) (f : Test) :
    Continuous (fun s => state ht (insert ht f s * a)) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  simp only [← map_sub, ← sub_mul]
  exact small ht (BulkDistribution.Bounded.const ht a) s continuous_id (continuous_time f)

theorem converge (f : Test) (a : algebra ht) {i : Times} {s : ℝ}
    (hi : Tendsto (fun n => coord (i n)) limit (𝓝 s)) :
    Tendsto (fun n => E t (fun x : Space n =>
      (spacing n * ∑ j, f (coord (i n), coord j) * x (i n,j)) * a.val n x)) limit
      (𝓝 (state ht (insert ht f s * a))) := by
  let g := fun n => sectionAt (coord (i n)) f
  have d : Tendsto (fun n => ‖g n - sectionAt s f‖) limit (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((continuous_time f).tendsto s).comp hi)
  have b (n : ℕ) : Bound ‖g n - sectionAt s f‖ (samples f i n - sample (sectionAt s f) n) := by
    have e : samples f i n - sample (sectionAt s f) n = sample (g n - sectionAt s f) n := by
      funext j
      simp [samples, sample, g, mul_sub]
    rw [e]
    exact bounded _ n
  have h := both ht (all f i) i hi (sectionAt s f) d (Eventually.of_forall b) a
  rw [insert, ← h]
  apply (BulkState.tendsto ht _).congr
  intro n
  change E t (fun x => (atRow ht i (all f i)).val n x * a.val n x) = _
  simp only [read_row, SliceEnergy.row, samples, sample, read]

end
end FromAxioms.SliceSections
