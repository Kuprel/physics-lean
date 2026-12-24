import math.WilsonCocycle

/-!
# The links and the continuity of the comparison

The functions `mismatch` and `cost` depend only on the links in the box of the line, and they are
continuous.
-/

set_option autoImplicit false

namespace Theory.WilsonCocycle
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ}

section
variable {u v w u' v' w' : Cell → Uni N}

theorem gust_same {j : ℕ} {y : Axis → ℤ} (h : Same (low A m (j+1) y) (high A m (j+1) y) w w')
    (k : Same (low A m (j+1) y) (high A m (j+1) y) u u') : gust A m w u j y = gust A m w' u' j y := by
  refine expect_congr rfl fun b hb => ?_
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad A (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
  have l1 : wide m • y - rad A m ≤ wide m • y := sub_le_self _ r0
  have l2 : wide m • y ≤ wide m • y + rad A m := le_add_of_nonneg_right r0
  have l3 : wide m • y - rad A m ≤ wide m • y + b := by
    rw [sub_eq_add_neg]
    exact add_le_add_right b1 _
  have l4 : wide m • y + b ≤ wide m • y + rad A m := add_le_add_right b2 _
  have s1 : Same (wide m • y - rad A m) (wide m • y + rad A m) (follow A m w u j) (follow A m w' u' j) :=
    fun f hf => follow_same (h.mono (low_le j hf.1) (le_high j hf.2))
      (k.mono (low_le j hf.1) (le_high j hf.2))
  have s2 : Same (wide m • y - rad A m) (wide m • y + rad A m) (knits A m j u) (knits A m j u') :=
    fun f hf => knits_same (k.mono (low_le j hf.1) (le_high j hf.2))
  rw [way_same s1 l1 l2 l3 l4,way_same s2 l1 l2 l3 l4]

theorem blur_same {j : ℕ} {y : Axis → ℤ} (h : Same (low A m j y) (high A m j y) w w')
    (k : Same (low A m j y) (high A m j y) u u') : blur A m w u j y = blur A m w' u' j y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    have r0 : 0 ≤ rad A (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
    have one (b : Axis → ℤ) (hb : b ∈ brick A m) : blur A m w u j (wide m • y + b) =
        blur A m w' u' j (wide m • y + b) := by
      obtain ⟨b1,b2⟩ := brick_rad hb
      have l3 : wide m • y - rad A m ≤ wide m • y + b := by
        rw [sub_eq_add_neg]
        exact add_le_add_right b1 _
      have l4 : wide m • y + b ≤ wide m • y + rad A m := add_le_add_right b2 _
      exact ih (h.mono (low_le j l3) (le_high j l4)) (k.mono (low_le j l3) (le_high j l4))
    have z := one 0 zero_brick
    rw [add_zero] at z
    rw [blur,blur,z,expect_congr rfl one,gust_same h k]

variable {J : ℕ} {c : Axis}

theorem low_unit : low A m J 0 ≤ low A m J (unit c) := by
  unfold low
  refine sub_le_sub_right ?_ _
  rw [smul_zero]
  exact zsmul_nonneg (unit_nonneg c) (pow_pos (wide_pos m) J).le

theorem high_unit : high A m J 0 ≤ high A m J (unit c) := by
  unfold high
  refine add_le_add_left ?_ _
  rw [smul_zero]
  exact zsmul_nonneg (unit_nonneg c) (pow_pos (wide_pos m) J).le

theorem cost_same (h : Same (low A m J 0) (high A m J (unit c)) w w')
    (k : Same (low A m J 0) (high A m J (unit c)) u u') : cost A m J c w u = cost A m J c w' u' := by
  have e : (0 : Axis → ℤ) + unit c = unit c := zero_add _
  rw [cost,cost,follow_same (e := (0,c)) (w' := w') (x' := u') (by rwa [e]) (by rwa [e]),
    knits_same (e := (0,c)) (y := u') (by rwa [e]),
    blur_same (y := 0) (h.mono le_rfl high_unit) (k.mono le_rfl high_unit),
    blur_same (y := unit c) (h.mono low_unit le_rfl) (k.mono low_unit le_rfl)]

theorem mismatch_same (h : Same (low A m J 0) (high A m J (unit c)) u u')
    (k : Same (low A m J 0) (high A m J (unit c)) v v') :
    mismatch A m J c u v = mismatch A m J c u' v' := by
  have e : (0 : Axis → ℤ) + unit c = unit c := zero_add _
  rw [mismatch,mismatch,knits_same (e := (0,c)) (y := u') (by rwa [e]),
    knits_same (e := (0,c)) (x := v) (y := v') (by rwa [e]),
    ties_same (v := 0) (h.mono le_rfl high_unit) (k.mono le_rfl high_unit) fun _ _ _ => rfl,
    ties_same (v := unit c) (h.mono low_unit le_rfl) (k.mono low_unit le_rfl) fun _ _ _ => rfl]

end

/-! ## Continuity -/

section
variable (A m) {X : Type*} [TopologicalSpace X] {f g : X → Cell → Uni N}

omit [Extra] in
theorem mean_cont {ι : Type*} (s : Finset ι) {F : ι → X → ℝ} (h : ∀ i, Continuous (F i)) :
    Continuous fun x => 𝔼 i ∈ s, F i x := by
  simp only [expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun i _ => h i).div_const _

theorem gust_cont (hf : Continuous f) (hg : Continuous g) (j : ℕ) (y : Axis → ℤ) :
    Continuous fun x => gust A m (f x) (g x) j y := by
  refine mean_cont _ fun b => ?_
  have a := (way_cont (wide m • y) b).comp (follow_cont A m hf hg j)
  have b := (way_cont (wide m • y) b).comp ((knits_cont A m j).comp hg)
  exact ((continuous_subtype_val.comp a).sub (continuous_subtype_val.comp b)).norm.pow 2

theorem blur_cont (hf : Continuous f) (hg : Continuous g) (j : ℕ) (y : Axis → ℤ) :
    Continuous fun x => blur A m (f x) (g x) j y := by
  induction j generalizing y with
  | zero => exact continuous_const
  | succ j ih =>
    exact (((ih _).const_mul 2).add (mean_cont _ fun b => ih _)).add
      ((gust_cont A m hf hg j y).const_mul 13)

theorem cost_cont (hf : Continuous f) (hg : Continuous g) (J : ℕ) (c : Axis) :
    Continuous fun x => cost A m J c (f x) (g x) := by
  have a : Continuous fun x => (follow A m (f x) (g x) J (0,c) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((continuous_apply (0,c)).comp (follow_cont A m hf hg J))
  have b : Continuous fun x => (knits A m J (g x) (0,c) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((continuous_apply (0,c)).comp ((knits_cont A m J).comp hg))
  have d := blur_cont A m hf hg J 0
  have e := blur_cont A m hf hg J (unit c)
  simp only [cost]
  exact ((a.sub b).norm.add d).add e

theorem mismatch_cont (hf : Continuous f) (hg : Continuous g) (J : ℕ) (c : Axis) :
    Continuous fun x => mismatch A m J c (f x) (g x) := by
  have t := ties_cont A m hf hg (k := fun _ _ => 1) continuous_const J
  have t0 : Continuous fun x => ties A m (f x) (g x) (fun _ => 1) J 0 := (continuous_apply _).comp t
  have t1 : Continuous fun x => ties A m (f x) (g x) (fun _ => 1) J (unit c) :=
    (continuous_apply _).comp t
  have a : Continuous fun x => (knits A m J (f x) (0,c) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((continuous_apply (0,c)).comp ((knits_cont A m J).comp hf))
  have b : Continuous fun x => knits A m J (g x) (0,c) :=
    (continuous_apply (0,c)).comp ((knits_cont A m J).comp hg)
  have p : Continuous fun x => ((ties A m (f x) (g x) (fun _ => 1) J 0 * knits A m J (g x) (0,c) *
      (ties A m (f x) (g x) (fun _ => 1) J (unit c))⁻¹ : Uni N) : Matrix N N ℂ) :=
    continuous_subtype_val.comp ((t0.mul b).mul t1.inv)
  simp only [mismatch]
  exact (a.sub p).norm

end

end
end Theory.WilsonCocycle
