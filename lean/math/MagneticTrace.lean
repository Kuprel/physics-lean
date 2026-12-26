import Mathlib
import math.Irreducible

/-!
# Proper-time traces in a constant Abelian color background

Use dimensionless z = |charge| × field × proper time. The orbital sum
is the Landau spectrum with its degeneracy, divided by the free heat
density. The vector shifts are 0, 0, ±2, the complex ghost has shift 0,
and the squared Dirac operator has two copies of ±1. Determinant powers
are respectively 1/2, −1 and −1/2. Only the ultraviolet, small-field
coefficient is used, so no large-time stability assumption is required.
-/
namespace Theory.MagneticTrace
open Filter Topology Real
noncomputable section

def orbital (z : ℝ) :=
  if z = 0 then 1 else 2*z * ∑' l : ℕ, exp (-((2*(l:ℝ)+1)*z))

theorem landau {z : ℝ} (hz : 0 < z) : orbital z = z / sinh z := by
  have f (l : ℕ) : exp (-((2*(l:ℝ)+1)*z)) = exp (-z) * exp (-2*z)^l := by
    rw [← exp_natCast_mul,← exp_add]
    congr 1
    ring
  have sm : exp (-2*z) < 1 := exp_lt_one_iff.mpr (by linarith)
  simp_rw [orbital,ite_eq_right hz.ne',f,tsum_mul_left,
    tsum_geometric_of_lt_one (exp_pos _).le sm]
  have eq : exp (-2*z) = exp (-z) * exp (-z) := by rw [← exp_add]; congr 1; ring
  have s := sub_pos.mpr sm
  have t := sinh_pos_iff.mpr hz
  field_simp
  rw [← neg_mul,div_eq_iff s.ne',sinh_eq,eq]
  have inv : exp z * exp (-z) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linear_combination inv

private theorem sinh_limit : Tendsto (fun z => sinh z / z) (𝓝[>] 0) (𝓝 1) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := cosh) (g' := fun _ => 1)
    (Eventually.of_forall hasDerivAt_sinh) (Eventually.of_forall hasDerivAt_id')
    (Eventually.of_forall fun _ => one_ne_zero)
  · simpa using! (continuous_sinh.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · exact nhdsWithin_le_nhds
  · simpa using! (continuous_cosh.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))

private theorem cosh_limit :
    Tendsto (fun z => (cosh z - 1)/z^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := sinh) (g' := fun z => 2*z)
  · exact Eventually.of_forall fun x => (hasDerivAt_cosh x).sub_const 1
  · exact Eventually.of_forall fun x => by simpa using! (hasDerivAt_id' x).pow 2
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (ne_of_gt hx)
  · simpa using! ((continuous_cosh.sub continuous_const).tendsto (0:ℝ)
      (f := fun z => cosh z - 1)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · simpa using! ((continuous_id'.pow 2).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · exact (sinh_limit.div_const 2).congr (fun z => by ring)

private theorem cubic :
    Tendsto (fun z => (sinh z - z)/z^3) (𝓝[>] 0) (𝓝 (1/6)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun z => cosh z - 1) (g' := fun z => 3*z^2)
  · exact Eventually.of_forall fun x => (hasDerivAt_sinh x).sub (hasDerivAt_id' x)
  · exact Eventually.of_forall fun x => by simpa using! (hasDerivAt_id' x).pow 3
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt hx))
  · simpa using! ((continuous_sinh.sub continuous_id').tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · simpa using! ((continuous_id'.pow 3).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · rw [show (1:ℝ)/6 = 1/2/3 by norm_num]
    exact (cosh_limit.div_const 3).congr (fun z => by ring)

theorem orbital_limit : Tendsto (fun z => (orbital z - 1)/z^2) (𝓝[>] 0) (𝓝 (-1/6)) := by
  have lim := (cubic.neg.div sinh_limit one_ne_zero)
  rw [div_one,← neg_div] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have z0 : 0 < z := hz
  have s := sinh_pos_iff.mpr z0
  simp only [Pi.div_apply]
  rw [landau z0]
  field_simp
  ring

/-- Gauge-field determinant and complex Faddeev–Popov determinant. -/
def vectorGhost (z : ℝ) :=
  orbital z * ((2 + exp (2*z) + exp (-2*z))/2 - 1)

/-- One four-component fundamental Dirac field. -/
def dirac (z : ℝ) := orbital z * (-(2*exp z + 2*exp (-z))/2)

theorem vector_limit :
    Tendsto (fun z => (vectorGhost z - vectorGhost 0)/z^2) (𝓝[>] 0) (𝓝 (11/6)) := by
  have h := orbital_limit.add (sinh_limit.const_mul 2)
  rw [show (-1:ℝ)/6 + 2*1 = 11/6 by norm_num] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have z0 : 0 < z := hz
  have s := sinh_pos_iff.mpr z0
  have e : vectorGhost z = orbital z * cosh (2*z) := by
    rw [vectorGhost,cosh_eq,neg_mul]; ring
  have e0 : vectorGhost 0 = 1 := by norm_num [vectorGhost,orbital]
  simp only [e,e0,landau z0,cosh_two_mul,cosh_sq]
  field_simp
  ring

theorem dirac_limit :
    Tendsto (fun z => (dirac z - dirac 0)/z^2) (𝓝[>] 0) (𝓝 (-2/3)) := by
  have h := (orbital_limit.add (cosh_limit.div sinh_limit one_ne_zero)).const_mul (-2)
  rw [show (-2:ℝ)*(-1/6+1/2/1) = -2/3 by norm_num] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have z0 : 0 < z := hz
  have s := sinh_pos_iff.mpr z0
  have e : dirac z = -2 * orbital z * cosh z := by rw [dirac,cosh_eq]; ring
  have e0 : dirac 0 = -2 := by norm_num [dirac,orbital]
  simp only [Pi.div_apply,e,e0,landau z0]
  field_simp
  ring

theorem charge {K : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun z => (K z - K 0)/z^2) (𝓝[>] 0) (𝓝 c)) (a : ℝ) :
    Tendsto (fun z => (K (|a| *z) - K 0)/z^2) (𝓝[>] 0) (𝓝 (c*a^2)) := by
  by_cases ha : a = 0
  · simp [ha]
  have pos := abs_pos.mpr ha
  have lim : Tendsto (fun z => |a| *z) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have t : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using! t.const_mul |a|
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_pos pos hz
  exact ((h.comp lim).mul_const (a^2)).congr fun z => by
    simp only [Function.comp_apply,mul_pow,sq_abs]
    field_simp

variable {N : ℕ} (q : Fin N → ℝ)

/-- The background is diagonal, traceless and normalized by tr(T²) = 1/2.
The commutator charges on matrix units are differences of its entries.
The extra scalar matrix has zero charge and cancels in the subtraction. -/
structure Cartan (q : Fin N → ℝ) : Prop where
  trace : ∑ i, q i = 0
  norm : ∑ i, q i ^ 2 = 1/2

theorem root_sum (h : Cartan q) : ∑ i, ∑ j, (q i - q j)^2 = N := by
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    h.trace,h.norm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_zero,sub_zero]
  ring

def response (f : ℕ) (z : ℝ) :=
  (∑ i, ∑ j, (vectorGhost (|q i - q j| * z) - vectorGhost 0)/z^2) +
    f * ∑ i, (dirac (|q i| * z) - dirac 0)/z^2

theorem heat_limit (h : Cartan q) (f : ℕ) :
    Tendsto (response q f) (𝓝[>] 0) (𝓝 ((11*N-2*(f:ℝ))/6)) := by
  have adj := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => charge vector_limit (q i-q j)
  have fund := tendsto_finsetSum Finset.univ fun i _ => charge dirac_limit (q i)
  have lim := adj.add (fund.const_mul (f:ℝ))
  simp only [← Finset.mul_sum, root_sum q h,h.norm] at lim
  rwa [show 11/6*(N:ℝ) + f*(-2/3*(1/2)) = (11*N-2*(f:ℝ))/6 by ring] at lim

end
end Theory.MagneticTrace
