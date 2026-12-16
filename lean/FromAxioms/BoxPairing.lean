import FromAxioms.PeriodicLimit
import FromAxioms.VacuumWick

/-!
# Recovering the periodic two-point sum from oscillator expectations

At finite momentum cutoff the first insertion is the field at the
origin. The second is smeared with a Schwartz test in the difference
variable. Both carry the periodic oscillator normalization √(Δk/(2ω)).
The cutoff is removed at each fixed volume.
-/
namespace FromAxioms.PeriodicVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open MomentumEndpoint
open FreeField

def scale (g : Grid) (m : ℝ) (n : Z) :=
  Real.sqrt (g.weight * (2 * energy m (g.node n))⁻¹)

def insertion (g : Grid) (m : ℝ) (f : Test) (s : Finset Z) (b : Bool) (n : s) : ℂ :=
  if b then scale g m n * f (onShell m (g.node n)) else scale g m n

theorem cutoff_expectation (g : Grid) (m : ℝ) (f : Test) (s : Finset Z) :
    moment (insertion g m f s) [false,true] = ∑ n ∈ s, (g.weight : ℂ) * value m f (g.node n) := by
  rw [lattice_wick,wick_two,cov,← Finset.sum_coe_sort s (fun n => (g.weight : ℂ) * value m f (g.node n))]
  apply Finset.sum_congr rfl
  intro n _
  have hw : 0 < g.weight := Finset.prod_pos fun i _ => g.pos i
  have he := (norm_nonneg _).trans (lower m (g.node n))
  have hs : scale g m n * scale g m n = g.weight * (2 * energy m (g.node n))⁻¹ :=
    Real.mul_self_sqrt (by positivity)
  simp only [insertion,Bool.false_eq_true,↓reduceIte,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,hs,value,Complex.real_smul]

theorem remove_cutoff {m : ℝ} (hm : 0 < m) (g : Grid) (f : Test) :
    Tendsto (fun s => moment (insertion g m f s) [false,true]) atTop (𝓝 (modeSum g m f)) := by
  simp_rw [cutoff_expectation]
  exact (mode_series hm g f).summable.hasSum


end
end FromAxioms.PeriodicVacuum
