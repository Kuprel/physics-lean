import math.EuclideanWordSUStrings

/-!
# The large-rank limit on surfaces with at least two handles

This uses the heat-kernel representation sum for a closed orientable surface and
Weyl's product for the dimensions as inputs. All nonconstant weights have dimension
at least N. Thus at genus g ≥ 2 their *total* contribution is bounded by their
torus contribution divided by N^(2g-2). Only the determinant charges survive for
U(N), and only the trivial representation survives for SU(N). The fundamental
representation supplies a lower bound with the same power of N for both groups.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-- The factor indexed by i < j in Weyl's dimension formula. -/
def weylFactor (v : ℕ → ℤ) (i j : ℕ) : ℝ :=
  1 + ((v i - v j : ℤ) : ℝ) / ((j - i : ℕ) : ℝ)

/-- Weyl's product on the first N entries of a highest weight. -/
def weylDim (N : ℕ) (v : ℕ → ℤ) : ℝ :=
  ∏ j ∈ range N, ∏ i ∈ range j, weylFactor v i j

def Flat (N : ℕ) (v : ℕ → ℤ) : Prop := ∀ i < N, v i = v 0

private theorem one_le_factor {v : ℕ → ℤ} {i j : ℕ} (h : v j ≤ v i) :
    1 ≤ weylFactor v i j := by
  have h0 : 0 ≤ ((v i - v j : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr h
  exact le_add_of_nonneg_right (div_nonneg h0 (Nat.cast_nonneg _))

private theorem factor_gap {v : ℕ → ℤ} {i j : ℕ} (h : v j < v i) :
    1 + 1 / ((j - i : ℕ) : ℝ) ≤ weylFactor v i j := by
  have h1 : 1 ≤ ((v i - v j : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ v i - v j)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))

theorem one_le_weylDim {N : ℕ} {v : ℕ → ℤ}
    (hv : ∀ i j, i ≤ j → j < N → v j ≤ v i) : 1 ≤ weylDim N v := by
  refine Finset.one_le_prod₀ fun j hj => Finset.one_le_prod₀ fun i hi => ?_
  exact one_le_factor (hv i j (mem_range.mp hi).le (mem_range.mp hj))

theorem weylDim_flat {N : ℕ} {v : ℕ → ℤ} (hv : Flat N v) : weylDim N v = 1 := by
  refine Finset.prod_eq_one fun j hj => Finset.prod_eq_one fun i hi => ?_
  have h := mem_range.mp hj
  simp [weylFactor, hv j h, hv i ((mem_range.mp hi).trans h)]

/-- Weyl factors for a drop by one, in order of increasing distance. -/
theorem weyl_telescopes (n : ℕ) :
    ∏ k ∈ range n, (1 + 1 / ((k + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, mul_one_div, div_self (by positivity)]
    push_cast
    rfl

/-- If the weight is nonconstant its dimension is at least N. Induct on the prefix.
At the first drop the new factors telescope to at least N. Later, the factor
from the first and last entries alone multiplies the previous bound by N/(N-1). -/
theorem weylDim_gap {N : ℕ} {v : ℕ → ℤ}
    (hv : ∀ i j, i ≤ j → j < N → v j ≤ v i) (hne : ¬ Flat N v) :
    (N : ℝ) ≤ weylDim N v := by
  induction N with
  | zero => exact (hne fun i hi => by omega).elim
  | succ n ih =>
    have hlt : v n < v 0 := by
      by_contra! h
      exact hne fun i hi => le_antisymm (hv _ _ (Nat.zero_le _) hi)
        (h.trans (hv i n (by omega) (by omega)))
    have hpre : ∀ i j, i ≤ j → j < n → v j ≤ v i :=
      fun i j hij hj => hv i j hij (by omega)
    rw [weylDim, Finset.prod_range_succ]
    change _ ≤ weylDim n v * ∏ i ∈ range n, weylFactor v i n
    by_cases h : Flat n v
    · rw [weylDim_flat h, one_mul, ← weyl_telescopes n, ← Finset.prod_range_reflect]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show n - 1 - i + 1 = n - i by omega]
      exact factor_gap (by rw [h i hi']; exact hlt)
    · have hn : 0 < n := by
        by_contra! hn
        exact h fun i hi => by omega
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hf : ∀ i ∈ range n, 1 ≤ weylFactor v i n :=
        fun i hi => one_le_factor (hv _ _ (mem_range.mp hi).le (by omega))
      have h0 : 1 + 1 / (n : ℝ) ≤ weylFactor v 0 n := by
        simpa using factor_gap hlt
      have hprod : weylFactor v 0 n ≤ ∏ i ∈ range n, weylFactor v i n := by
        rw [← Finset.prod_singleton (f := fun i => weylFactor v i n) 0]
        exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.mpr
          (mem_range.mpr hn)) (fun i hi => by
            rw [mem_singleton.mp hi]
            exact zero_le_one.trans (hf _ (mem_range.mpr hn))) (fun i hi _ => hf i hi)
      calc
        ((n + 1 : ℕ) : ℝ) = n * (1 + 1 / (n : ℝ)) := by
          rw [mul_add, mul_one, mul_one_div, div_self hn'.ne', Nat.cast_add_one]
        _ ≤ _ := mul_le_mul (ih hpre h) (h0.trans hprod) (by positivity)
          (zero_le_one.trans (one_le_weylDim hpre))

/-- Weyl's dimension evaluated on a highest weight. -/
def dimension {N : ℕ} (w : Weight N) : ℝ := weylDim N (entry w.val)

theorem dimension_ge_one {N : ℕ} (w : Weight N) : 1 ≤ dimension w :=
  one_le_weylDim (fun _ _ => entry_anti w)

theorem dimension_ge_rank {N : ℕ} (w : Weight N) (h : ¬ Flat N (entry w.val)) :
    (N : ℝ) ≤ dimension w :=
  weylDim_gap (fun _ _ => entry_anti w) h

section Comparison
variable {N : ℕ} {ι : Type*} (w : ι → Weight N) (f : ι → ℝ)

/-- The terms with constant highest weight. -/
def flatPart : ι → ℝ := Set.indicator {i | Flat N (entry (w i).val)} f

/-- The heat-kernel sum with h extra handles beyond the torus. -/
def handleTerm (h : ℕ) (i : ι) : ℝ := f i / dimension (w i) ^ (2 * h)

theorem handle_summable (h : ℕ) (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    Summable (handleTerm w f h) := by
  have hdim (i : ι) : 1 ≤ dimension (w i) ^ (2 * h) := one_le_pow₀ (dimension_ge_one _)
  exact Summable.of_nonneg_of_le (fun i => div_nonneg (hf i) (zero_le_one.trans (hdim i)))
    (fun i => div_le_self (hf i) (hdim i)) hs

private theorem term_bounds (h : ℕ) (hN : 1 ≤ N) (hf : ∀ i, 0 ≤ f i) (i : ι) :
    0 ≤ handleTerm w f h i - flatPart w f i ∧
    handleTerm w f h i - flatPart w f i ≤ (f i - flatPart w f i) / (N : ℝ) ^ (2 * h) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hi : Flat N (entry (w i).val)
  · have he : dimension (w i) = 1 := weylDim_flat hi
    have hmem : i ∈ {j | Flat N (entry (w j).val)} := hi
    rw [flatPart, Set.indicator_of_mem hmem, handleTerm, he]
    simp
  · have hmem : i ∉ {j | Flat N (entry (w j).val)} := hi
    rw [flatPart, Set.indicator_of_notMem hmem, sub_zero, sub_zero, handleTerm]
    have hle := pow_le_pow_left₀ hp.le (dimension_ge_rank (w i) hi) (2 * h)
    exact ⟨div_nonneg (hf i) ((pow_pos hp _).le.trans hle),
      div_le_div_of_nonneg_left (hf i) (pow_pos hp _) hle⟩

/-- At finite rank, each handle suppresses the whole nonconstant part by at least N². -/
theorem handle_bounds (h : ℕ) (hN : 1 ≤ N) (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    0 ≤ (∑' i, handleTerm w f h i) - ∑' i, flatPart w f i ∧
    (∑' i, handleTerm w f h i) - ∑' i, flatPart w f i ≤
      ((∑' i, f i) - ∑' i, flatPart w f i) / (N : ℝ) ^ (2 * h) := by
  have hc : Summable (flatPart w f) := hs.indicator _
  have hg := handle_summable w f h hf hs
  have e := term_bounds w f h hN hf
  rw [← hg.tsum_sub hc, ← hs.tsum_sub hc, ← tsum_div_const]
  exact ⟨tsum_nonneg fun i => (e i).1, (hg.sub hc).tsum_le_tsum (fun i => (e i).2)
    ((hs.sub hc).div_const _)⟩

/-- One nonconstant weight bounds the remainder from below. -/
private theorem handle_lower (h : ℕ) (hN : 1 ≤ N) (hf : ∀ i, 0 ≤ f i) (hs : Summable f)
    (j : ι) (hj : ¬ Flat N (entry (w j).val)) :
    f j / dimension (w j) ^ (2 * h) ≤ (∑' i, handleTerm w f h i) - ∑' i, flatPart w f i := by
  have hc : Summable (flatPart w f) := hs.indicator _
  have hg := handle_summable w f h hf hs
  have hj' : j ∉ {i | Flat N (entry (w i).val)} := hj
  have hle := (hg.sub hc).le_tsum j (fun i _ => (term_bounds w f h hN hf i).1)
  rw [hg.tsum_sub hc, show flatPart w f j = 0 from Set.indicator_of_notMem hj' f, sub_zero] at hle
  exact hle

end Comparison

/-- Migdal's representation sum on a closed orientable surface of genus 1+h for U(N). -/
def surfaceZ (N h : ℕ) (t : ℝ) : ℝ :=
  ∑' w, handleTerm (fun w : Weight N => w)
    (fun w => Real.exp (-(t / (2 * N) * casimir N w.val))) h w

/-- The SU(N) weights, represented with final entry zero. -/
abbrev SUWeight (N : ℕ) := {w : Weight N // entry w.val (N - 1) = 0}

/-- Migdal's representation sum on a closed orientable surface of genus 1+h for SU(N). -/
def surfaceZSU (N h : ℕ) (t : ℝ) : ℝ :=
  ∑' w, handleTerm (fun w : SUWeight N => w.val)
    (fun w => Real.exp (-(t / (2 * N) * casimirSU N w.val.val))) h w

theorem surfaceZ_torus (N : ℕ) (t : ℝ) : surfaceZ N 0 t = torusZ N t := by
  simp only [surfaceZ, handleTerm, mul_zero, pow_zero, div_one, torusZ]

theorem surfaceZSU_torus (N : ℕ) (t : ℝ) : surfaceZSU N 0 t = torusZSU N t := by
  simp only [surfaceZSU, handleTerm, mul_zero, pow_zero, div_one, torusZSU]

/-- A power of the determinant, including negative powers. -/
def detWeight (N : ℕ) (m : ℤ) : Weight N := ⟨fun _ => m, fun _ _ _ => le_rfl⟩

theorem casimir_det (N : ℕ) (m : ℤ) : casimir N (detWeight N m).val = N * m ^ 2 := by
  rw [casimir_entry]
  have e : casimirN N (entry (detWeight N m).val) = casimirN N (fun _ => m) :=
    casimirN_congr fun i hi => by simp [entry, hi, detWeight]
  rw [e, casimirN, ← Finset.mul_sum, sum_lin]
  ring

theorem flat_det {N : ℕ} (hN : 1 ≤ N) (m : ℤ) : Flat N (entry (detWeight N m).val) := by
  intro i hi
  simp [entry, hi, show 0 < N by omega, detWeight]

private theorem eq_det {N : ℕ} (w : Weight N) (hw : Flat N (entry w.val)) :
    detWeight N (entry w.val 0) = w := by
  apply Subtype.ext
  funext i
  exact (hw i.val i.isLt).symm.trans (by simp [entry])

/-- The constant U(N) weights always give exactly the U(1) flux sum. -/
theorem flat_sum {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ∑' w, flatPart (fun w : Weight N => w)
      (fun w => Real.exp (-(t / (2 * N) * casimir N w.val))) w =
      ∑' m : ℤ, Winding.fluxWeight t m := by
  have h0 : 0 < N := by omega
  have hi : Function.Injective (detWeight N) := fun _ _ h =>
    congrArg (fun w : Weight N => w.val ⟨0,h0⟩) h
  have hr : {w : Weight N | Flat N (entry w.val)} ⊆ Set.range (detWeight N) :=
    fun w hw => ⟨_, eq_det w hw⟩
  rw [flatPart, ← hi.tsum_eq (Set.support_indicator_subset.trans hr)]
  refine tsum_congr fun m => ?_
  have hm : detWeight N m ∈ {w : Weight N | Flat N (entry w.val)} := flat_det hN m
  rw [Set.indicator_of_mem hm, casimir_det, Winding.fluxWeight]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  congr 1
  push_cast
  field_simp

/-- The only constant SU(N) representative with last entry zero is the vacuum. -/
theorem flat_sum_SU {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ∑' w, flatPart (fun w : SUWeight N => w.val)
      (fun w => Real.exp (-(t / (2 * N) * casimirSU N w.val.val))) w = 1 := by
  have hv : entry (detWeight N 0).val (N - 1) = 0 := by simp [entry, detWeight]
  let v : SUWeight N := ⟨detWeight N 0, hv⟩
  have hm : v ∈ {w : SUWeight N | Flat N (entry w.val.val)} := flat_det hN 0
  rw [flatPart, tsum_eq_single v, Set.indicator_of_mem hm]
  · have hc : casimirSU N v.val.val = 0 := by
      change casimirSU N (detWeight N 0).val = 0
      rw [casimirSU, casimir_det]
      simp [detWeight]
    rw [hc]
    simp
  · intro w h
    apply Set.indicator_of_notMem
    intro hw
    have e : entry w.val.val 0 = 0 := (hw (N - 1) (by omega)).symm.trans w.property
    have he := eq_det w.val hw
    rw [e] at he
    exact h (Subtype.ext he.symm)

/-- Finite-rank estimate relative to the U(1) sector. -/
theorem surfaceZ_bounds {N : ℕ} (hN : 1 ≤ N) (h : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ surfaceZ N h t - ∑' m : ℤ, Winding.fluxWeight t m ∧
    surfaceZ N h t - (∑' m : ℤ, Winding.fluxWeight t m) ≤
      (torusZ N t - ∑' m : ℤ, Winding.fluxWeight t m) / (N : ℝ) ^ (2 * h) := by
  have hb := handle_bounds (fun w : Weight N => w) _ h hN (fun _ => (Real.exp_pos _).le)
    (torusZ_summable hN ht)
  rw [flat_sum hN] at hb
  exact hb

/-- Finite-rank estimate relative to the SU(N) vacuum. -/
theorem surfaceZSU_bounds {N : ℕ} (hN : 1 ≤ N) (h : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ surfaceZSU N h t - 1 ∧ surfaceZSU N h t - 1 ≤
      (torusZSU N t - 1) / (N : ℝ) ^ (2 * h) := by
  have hb := handle_bounds (fun w : SUWeight N => w.val) _ h hN (fun _ => (Real.exp_pos _).le)
    (torusZSU_summable hN ht)
  rw [flat_sum_SU hN] at hb
  exact hb

private theorem handle_limit {f z : ℕ → ℝ} {a b : ℝ} {h : ℕ} (hh : 0 < h)
    (hz : Tendsto z atTop (𝓝 b))
    (hb : ∀ N, 1 ≤ N → 0 ≤ f N - a ∧ f N - a ≤ (z N - a) / (N : ℝ) ^ (2 * h)) :
    Tendsto f atTop (𝓝 a) := by
  have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * h)) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 * h ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hu := ((hz.sub_const a).div_atTop hp).add_const a
  rw [zero_add] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (eventually_atTop.mpr ⟨1, fun N hN => sub_nonneg.mp (hb N hN).1⟩)
    (eventually_atTop.mpr ⟨1, fun N hN => sub_le_iff_le_add.mp (hb N hN).2⟩)

/-- At every fixed genus 1+h ≥ 2, only determinant charges remain for U(N). -/
theorem surfaceZ_tendsto {h : ℕ} (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => surfaceZ N h t) atTop (𝓝 (∑' m : ℤ, Winding.fluxWeight t m)) :=
  handle_limit hh (torusZ_tendsto ht) (fun _ hN => surfaceZ_bounds hN h ht)

/-- At every fixed genus 1+h ≥ 2, only the vacuum remains for SU(N). -/
theorem surfaceZSU_tendsto {h : ℕ} (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => surfaceZSU N h t) atTop (𝓝 1) :=
  handle_limit hh (torusZSU_tendsto ht) (fun _ hN => surfaceZSU_bounds hN h ht)

/-! ## Sharpness of the power of N -/

/-- The defining representation, with one box in the first row. -/
def fundamental (N : ℕ) : Weight N where
  val i := if i.val = 0 then 1 else 0
  property := by
    intro i j hij
    have := Fin.le_def.mp hij
    dsimp only
    split_ifs <;> omega

theorem entry_fundamental {N i : ℕ} (hi : i < N) :
    entry (fundamental N).val i = if i = 0 then 1 else 0 := by
  simp [entry, fundamental, hi]

theorem fundamental_nonflat {N : ℕ} (hN : 2 ≤ N) :
    ¬ Flat N (entry (fundamental N).val) := by
  intro h
  have he := h 1 (by omega)
  rw [entry_fundamental (by omega : 1 < N), entry_fundamental (by omega : 0 < N)] at he
  simp at he

theorem dimension_fundamental {N : ℕ} (hN : 1 ≤ N) : dimension (fundamental N) = N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  rw [dimension, weylDim, Finset.prod_range_succ', ← weyl_telescopes n]
  rw [Finset.range_zero, Finset.prod_empty, mul_one]
  refine Finset.prod_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [Finset.prod_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos j))]
  · simp [weylFactor, entry_fundamental (by omega : 0 < n + 1),
      entry_fundamental (by omega : j + 1 < n + 1)]
  · intro i hi h0
    have := mem_range.mp hi
    simp [weylFactor, entry_fundamental (by omega : i < n + 1),
      entry_fundamental (by omega : j + 1 < n + 1), h0]

theorem casimir_fundamental {N : ℕ} (hN : 1 ≤ N) :
    casimir N (fundamental N).val = N := by
  rw [casimir_entry, casimirN, Finset.sum_eq_single_of_mem 0 (mem_range.mpr hN)]
  · simp [entry_fundamental hN]
  · intro i hi h0
    simp [entry_fundamental (mem_range.mp hi), h0]

theorem casimirSU_fundamental {N : ℕ} (hN : 1 ≤ N) :
    casimirSU N (fundamental N).val = (N : ℝ) - 1 / N := by
  have e : ∑ i, (fundamental N).val i = 1 := by
    rw [sum_entry, Finset.sum_eq_single_of_mem 0 (mem_range.mpr hN)]
    · simp [entry_fundamental hN]
    · intro i hi h0
      simp [entry_fundamental (mem_range.mp hi), h0]
  rw [casimirSU, casimir_fundamental hN, e]
  simp

/-- The fundamental term makes the bound sharp in its power of N. -/
theorem surfaceZ_lower {N : ℕ} (hN : 2 ≤ N) (h : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(t / 2)) / (N : ℝ) ^ (2 * h) ≤
      surfaceZ N h t - ∑' m : ℤ, Winding.fluxWeight t m := by
  have h1 : 1 ≤ N := by omega
  have hl := handle_lower (fun w : Weight N => w) _ h h1 (fun _ => (Real.exp_pos _).le)
    (torusZ_summable h1 ht) (fundamental N) (fundamental_nonflat hN)
  have hp : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : t / (2 * (N : ℝ)) * (N : ℝ) = t / 2 := by field_simp
  rw [flat_sum h1, dimension_fundamental h1, casimir_fundamental h1, Int.cast_natCast, he] at hl
  exact hl

/-- The SU(N) fundamental term is at least the same lower bound. -/
theorem surfaceZSU_lower {N : ℕ} (hN : 2 ≤ N) (h : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(t / 2)) / (N : ℝ) ^ (2 * h) ≤ surfaceZSU N h t - 1 := by
  have h1 : 1 ≤ N := by omega
  have hv : entry (fundamental N).val (N - 1) = 0 := by
    rw [entry_fundamental (by omega), ite_eq_right (by omega)]
  let v : SUWeight N := ⟨fundamental N,hv⟩
  have hl := handle_lower (fun w : SUWeight N => w.val) _ h h1 (fun _ => (Real.exp_pos _).le)
    (torusZSU_summable h1 ht) v (fundamental_nonflat hN)
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : t / (2 * (N : ℝ)) * (N : ℝ) = t / 2 := by field_simp
  rw [flat_sum_SU h1, show v.val = fundamental N from rfl, dimension_fundamental h1,
    casimirSU_fundamental h1] at hl
  refine le_trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (by positivity)) hl
  rw [← he]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end
end Theory.EuclideanWord.Strings
