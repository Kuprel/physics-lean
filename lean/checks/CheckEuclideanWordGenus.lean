import math.EuclideanWordGenus

/-!
# Checks for the higher-genus bounds

Evaluate the bare Weyl product, recover the torus at h = 0, and test the
genus-two bounds and the two large-N limits. Here h counts extra handles.
-/
open Theory.EuclideanWord Theory.EuclideanWord.Strings
open Filter Topology Finset
open scoped Nat Real

example : weylDim 3 (Strings.entry ![1, 0, 0]) = 3 := by
  norm_num [weylDim, weylFactor, Strings.entry, Finset.prod_range_succ]

example : weylDim 3 (Strings.entry ![1, 0, -1]) = 8 := by
  norm_num [weylDim, weylFactor, Strings.entry, Finset.prod_range_succ]

example : weylDim 4 (Strings.entry ![1, 1, 0, 0]) = 6 := by
  norm_num [weylDim, weylFactor, Strings.entry, Finset.prod_range_succ]

example : dimension (detWeight 4 (-3)) = 1 := weylDim_flat (flat_det (by decide) _)
example : casimir 4 (detWeight 4 (-3)).val = 36 := by rw [casimir_det]; norm_num
example : casimirSU 3 (fundamental 3).val = 8 / 3 := by
  rw [casimirSU_fundamental (by decide)]
  norm_num

example (t : ℝ) : surfaceZ 3 0 t = torusZ 3 t := surfaceZ_torus _ _
example (t : ℝ) : surfaceZSU 3 0 t = torusZSU 3 t := surfaceZSU_torus _ _

example : Real.exp (-1) / 9 ≤ surfaceZSU 3 1 2 - 1 ∧
    surfaceZSU 3 1 2 - 1 ≤ (torusZSU 3 2 - 1) / 9 := by
  have lo := surfaceZSU_lower (by decide : 2 ≤ 3) 1 (by norm_num : (0 : ℝ) < 2)
  have hi := (surfaceZSU_bounds (by decide : 1 ≤ 3) 1 (by norm_num : (0 : ℝ) < 2)).2
  norm_num at lo hi
  exact ⟨lo,sub_le_iff_le_add.mpr hi⟩

example : Tendsto (fun N => surfaceZ N 1 1) atTop
    (𝓝 (∑' m : ℤ, Winding.fluxWeight 1 m)) := surfaceZ_tendsto one_pos one_pos

example : Tendsto (fun N => surfaceZSU N 2 1) atTop (𝓝 1) :=
  surfaceZSU_tendsto (by decide) one_pos

#print axioms Strings.one_le_weylDim
#print axioms Strings.weylDim_flat
#print axioms Strings.weylDim_gap
#print axioms Strings.dimension_ge_rank
#print axioms Strings.handle_summable
#print axioms Strings.handle_bounds
#print axioms Strings.surfaceZ_torus
#print axioms Strings.surfaceZSU_torus
#print axioms Strings.casimir_det
#print axioms Strings.flat_sum
#print axioms Strings.flat_sum_SU
#print axioms Strings.surfaceZ_bounds
#print axioms Strings.surfaceZSU_bounds
#print axioms Strings.surfaceZ_tendsto
#print axioms Strings.surfaceZSU_tendsto
#print axioms Strings.dimension_fundamental
#print axioms Strings.casimir_fundamental
#print axioms Strings.casimirSU_fundamental
#print axioms Strings.surfaceZ_lower
#print axioms Strings.surfaceZSU_lower
