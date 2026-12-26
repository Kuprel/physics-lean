import Mathlib
import math.Irreducible

/-!
# Rectangular momentum cells of a periodic three-dimensional box

The mode spacing in each direction is 2π/Lᵢ. The continuum normalization
is d³k with the same Fourier convention in the sum and the integral.
-/
namespace Theory.PeriodicVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap

abbrev K := Fin 3 → ℝ
abbrev Z := Fin 3 → ℤ

structure Grid where
  step : K
  pos : ∀ i, 0 < step i

namespace Grid
variable (g : Grid)

def node (n : Z) : K := fun i => (n i : ℝ) * g.step i
def index (k : K) : Z := fun i => ⌊k i / g.step i⌋
def snap (k : K) := g.node (g.index k)
def cell (n : Z) := {k | g.index k = n}
def weight := ∏ i, g.step i

theorem index_measurable : Measurable g.index :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).div_const _).floor

theorem snap_measurable : Measurable g.snap :=
  (measurable_of_countable g.node).comp g.index_measurable

theorem cell_measurable (n : Z) : MeasurableSet (g.cell n) :=
  g.index_measurable (measurableSet_singleton n)

theorem cell_eq (n : Z) :
    g.cell n = univ.pi (fun i => Ico (g.node n i) (g.node n i + g.step i)) := by
  ext k
  simp only [cell,mem_ofPred_eq,funext_iff,index,Int.floor_eq_iff,mem_univ_pi,mem_Ico,node]
  apply forall_congr'
  intro i
  rw [le_div_iff₀ (g.pos i),div_lt_iff₀ (g.pos i),add_mul,one_mul]

theorem volume_cell (n : Z) : volume.real (g.cell n) = g.weight := by
  rw [Measure.real,cell_eq,Real.volume_pi_Ico,ENNReal.toReal_prod]
  simp [weight,ENNReal.toReal_ofReal (g.pos _).le]

theorem partition : ⋃ n, g.cell n = univ :=
  eq_univ_of_forall fun k => mem_iUnion.mpr ⟨g.index k,rfl⟩

theorem disjoint : Pairwise (Function.onFun Disjoint g.cell) := by
  intro n m h
  exact Set.disjoint_left.mpr fun k hn hm => h ((show g.index k = n from hn).symm.trans hm)

theorem error (k : K) : ‖k - g.snap k‖ ≤ ‖g.step‖ := by
  have h : k ∈ g.cell (g.index k) := rfl
  rw [cell_eq,mem_univ_pi] at h
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply,snap,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h i).1)]
  have hb := norm_le_pi_norm g.step i
  rw [Real.norm_eq_abs,abs_of_pos (g.pos i)] at hb
  linarith [(h i).2]

theorem integrate (F : K → ℂ) (h : Integrable (fun k => F (g.snap k))) :
    HasSum (fun n => (g.weight : ℂ) * F (g.node n)) (∫ k, F (g.snap k)) := by
  have hs := hasSum_integral_iUnion g.cell_measurable g.disjoint (h.integrableOn (s := ⋃ n, g.cell n))
  rw [g.partition,setIntegral_univ] at hs
  refine hs.congr_fun fun n => ?_
  rw [setIntegral_congr_fun (g := fun _ => F (g.node n)) (g.cell_measurable n)
    (fun k hk => by rw [snap,show g.index k = n from hk]),setIntegral_const,volume_cell,
    Complex.real_smul]

end Grid


def periodic (L : K) (h : ∀ i, 0 < L i) : Grid :=
  ⟨fun i => 2 * Real.pi / L i,fun i => div_pos (by positivity) (h i)⟩

variable {ι : Type*} {u : Filter ι} {g : ι → Grid}

theorem large_box {L : ι → K} (h : ∀ n i, 0 < L n i)
    (hL : ∀ i, Tendsto (fun n => L n i) u atTop) :
    Tendsto (fun n => (periodic (L n) (h n)).step) u (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.div_atTop (hL i)

theorem snap_limit (hg : Tendsto (fun i => (g i).step) u (𝓝 0)) (k : K) :
    Tendsto (fun i => (g i).snap k) u (𝓝 k) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (g := fun i => ‖(g i).step‖) (fun _ => norm_nonneg _) (fun i => by rw [norm_sub_rev]; exact (g i).error k)
    (by simpa using hg.norm)

theorem growth (g : Grid) (k : K) :
    1 + ‖k‖ ≤ (1+‖g.step‖)*(1+‖g.snap k‖) := by
  nlinarith [norm_le_norm_sub_add k (g.snap k),g.error k,
    mul_nonneg (norm_nonneg g.step) (norm_nonneg (g.snap k))]


end
end Theory.PeriodicVacuum
