import Mathlib
import math.Irreducible

/-!
# Periodic box modes as an integral of a step function

For a periodic box with side 2π/a the wave vectors are a times integer
vectors. Each momentum cell has volume a^d. No cutoff is imposed on the
integer vectors. We control the cell nearest the origin separately.
-/
namespace Theory.ModeLattice
open MeasureTheory Set Real Filter Topology
noncomputable section
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Modes (d : ℕ) := Fin d → ℤ
variable {d : ℕ} {a : ℝ}

def mode (a : ℝ) (z : Modes d) : Space d := WithLp.toLp 2 fun i => (z i : ℝ) * a
def index (a : ℝ) (x : Space d) : Modes d := fun i => ⌊x i / a⌋
def cell (a : ℝ) (z : Modes d) := {x : Space d | index a x = z}
def step (a : ℝ) (F : Space d → ℝ) (x : Space d) := F (mode a (index a x))

theorem index_meas (a : ℝ) : Measurable (index (d:=d) a) := by
  apply Measurable.of_eval
  intro i
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.div_const a).floor

theorem cell_meas (a : ℝ) (z : Modes d) : MeasurableSet (cell a z) :=
  (index_meas a) (measurableSet_singleton z)

theorem step_meas (a : ℝ) (F : Space d → ℝ) : Measurable (step a F) :=
  (measurable_of_countable (fun z : Modes d => F (mode a z))).comp (index_meas a)

theorem cell_volume (ha : 0 < a) (z : Modes d) : volume.real (cell a z) = a^d := by
  let box (i : Fin d) := Ico ((z i : ℝ)*a) (((z i : ℝ)+1)*a)
  have H : cell a z = WithLp.ofLp ⁻¹' (univ.pi box) := by
    ext x
    simp only [cell,index,Set.mem_ofPred_eq,funext_iff,Int.floor_eq_iff,le_div_iff₀ ha,
      div_lt_iff₀ ha,mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,box,mem_Ico]
  have hmeas : MeasurableSet (univ.pi box) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico
  rw [Measure.real,H,(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    hmeas.nullMeasurableSet, volume_pi_pi]
  simp [box,Real.volume_Ico,add_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ha.le]

theorem sum_eq (ha : 0 < a) (F : Space d → ℝ) (hi : Integrable (step a F)) :
    HasSum (fun z : Modes d => a^d * F (mode a z)) (∫ x, step a F x) := by
  have cover : ⋃ z : Modes d, cell a z = univ := by
    exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨index a x,rfl⟩
  have hd : Pairwise (Function.onFun Disjoint (cell (d:=d) a)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ h₁ h₂ => h (Eq.trans (Eq.symm h₁) h₂)
  have h := hasSum_integral_iUnion (f:=step a F) (μ:=volume) (cell_meas a) hd
    (by rw [cover, integrableOn_univ]; exact hi)
  rw [cover, setIntegral_univ] at h
  have he (z : Modes d) : (∫ x in cell a z, step a F x) = a^d * F (mode a z) := by
    rw [setIntegral_congr_fun (f:=step a F) (g:=fun _ => F (mode a z)) (cell_meas a z)
      (fun x hx => by rw [step,show index a x = z from hx]),setIntegral_const,
      cell_volume ha, smul_eq_mul]
  simp_rw [he] at h
  exact h
end
end Theory.ModeLattice
