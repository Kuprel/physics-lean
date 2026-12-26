import math.WilsonTwistA

/-!
# Lines of type a and symmetric lines: locality

The change of gauge `spin a m j y X` depends only on the links whose distance from X is at most
(B^j-1)/2 in every direction. So the lines `twist a m j c` and `hub m j c` form families of lines
in the sense of `Beam` (`twist_beam`, `hub_beam`).
-/

set_option autoImplicit false

namespace Theory.WilsonTwistStep
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open Theory.WilsonBend Theory.WilsonFoldChain Theory.WilsonSlack Theory.WilsonTwist
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-! ## Boxes -/

theorem unit_at (a i : Axis) : (unit a : Axis → ℤ) i = if i = a then 1 else 0 := by
  simp [unit,Pi.single_apply]

theorem rad_univ (r : ℤ) (i : Axis) : rad (univ : Finset Axis) r i = r := by simp [rad]

theorem rad_others (a i : Axis) (r : ℤ) : rad (others a) r i = if i = a then 0 else r := by
  by_cases h : i = a <;> simp [rad,mem_others,h]

theorem brick_scale {A : Finset Axis} {m : ℕ} {v : Axis → ℤ} (h : v ∈ brick A m) (j : ℕ)
    (i : Axis) :
    -(wide m ^ j * m) ≤ wide m ^ j * v i ∧ wide m ^ j * v i ≤ wide m ^ j * m := by
  have p := (pow_pos (wide_pos m) j).le
  have b := abs_le.mp (brick_abs h i)
  exact ⟨by nlinarith only [p,b.1],mul_le_mul_of_nonneg_left b.2 p⟩

theorem update_brick {m : ℕ} {v : Axis → ℤ} (h : v ∈ brick univ m) (a : Axis) :
    Function.update v a 0 ∈ brick (others a) m := by
  rw [mem_brick] at h ⊢
  intro i
  have b := h i
  rw [ite_eq_left (mem_univ i)] at b
  by_cases k : i = a
  · subst k
    simp [mem_others]
  · simpa [mem_others,k] using b

/-! ## Locality -/

section
variable {a c : Axis} {m j : ℕ} {y y' : Cell → Uni N} {X b : Axis → ℤ}

/-- The path through the block of level j+1 around X. -/
theorem way_knits_same {A : Finset Axis} (hb : b ∈ brick A m)
    (h : Same (X - rad A (span m (j+1))) (X + rad A (span m (j+1))) y y') :
    way (knits A m j (shift X y)) 0 b = way (knits A m j (shift X y')) 0 b := by
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad A (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
  refine way_same (lo := -rad A m) (hi := rad A m) (fun e he => knits_same ?_)
    (neg_nonpos.mpr r0) r0 (by rwa [zero_add]) (by rwa [zero_add])
  refine (Same.shift h X).mono ?_ ?_
  · calc X - rad A (span m (j+1)) - X = low A m (j+1) 0 := by
          rw [low,smul_zero]
          abel
      _ ≤ _ := low_le j (by
          rw [smul_zero,zero_sub]
          exact he.1)
  · calc high A m j (e.1 + unit e.2) ≤ high A m (j+1) 0 := le_high j (by
          rw [smul_zero,zero_add]
          exact he.2)
      _ = _ := by
          rw [high,smul_zero]
          abel

theorem spin_same (h : Same (X - rad univ (span m j)) (X + rad univ (span m j)) y y') :
    spin a m j y X = spin a m j y' X := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    rw [spin,spin]
    refine mid_congr (mem_product.mpr ⟨zero_brick,zero_stretch m j⟩) fun i hi => ?_
    obtain ⟨h1,h2⟩ := mem_product.mp hi
    rw [mem_stretch] at h2
    have S : span m (j+1) = span m j + wide m ^ j * m := rfl
    have S0 := span_nonneg m j
    have ba := brick_scale h1 j a
    have e1 : poles a m (j+1) y X (wide m ^ j * i.1 a + i.2) =
        poles a m (j+1) y' X (wide m ^ j * i.1 a + i.2) := by
      refine poles_same (h.mono (fun k => ?_) fun k => ?_) <;>
      · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ,rad_others]
        split_ifs <;> omega
    have e2 : trail a m j y (X + (wide m ^ j * i.1 a + i.2) • unit a) (Function.update i.1 a 0) =
        trail a m j y' (X + (wide m ^ j * i.1 a + i.2) • unit a) (Function.update i.1 a 0) := by
      refine way_knits_same (update_brick h1 a) (h.mono (fun k => ?_) fun k => ?_) <;>
      · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ,rad_others]
        split_ifs <;> omega
    have e3 : poles a m j y (X + wide m ^ j • i.1) i.2 =
        poles a m j y' (X + wide m ^ j • i.1) i.2 := by
      refine poles_same (h.mono (fun k => ?_) fun k => ?_) <;>
      · have bk := brick_scale h1 j k
        simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ,rad_others]
        split_ifs <;> omega
    have e4 : spin a m j y (X + wide m ^ j • i.1) = spin a m j y' (X + wide m ^ j • i.1) := by
      refine ih (h.mono (fun k => ?_) fun k => ?_) <;>
      · have bk := brick_scale h1 j k
        simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,rad_univ]
        omega
    rw [e1,e2,e3,e4,way_knits_same h1 h]

theorem frame_same (h : Same (X - rad univ (span m j))
    (X + wide m ^ j • unit c + rad univ (span m j)) y y') :
    frame a m j y X c = frame a m j y' X c := by
  have S0 := span_nonneg m j
  have p := (pow_pos (wide_pos m) j).le
  unfold frame
  split_ifs with k
  · subst k
    refine poles_same (h.mono (fun k => ?_) fun k => ?_) <;>
    · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ,rad_others]
      split_ifs <;> omega
  · refine mid_congr (zero_stretch m j) fun s hs => ?_
    rw [mem_stretch] at hs
    have e1 : poles a m j y X s = poles a m j y' X s := by
      refine poles_same (h.mono (fun k => ?_) fun k => ?_) <;>
      · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ,rad_others]
        split_ifs <;> omega
    have e2 : cord (others a) m j y (X + s • unit a) c =
        cord (others a) m j y' (X + s • unit a) c := by
      refine cord_same (h.mono (fun k => ?_) fun k => ?_) <;>
      · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ,rad_others]
        split_ifs <;> omega
    have e3 : poles a m j y (X + wide m ^ j • unit c) s =
        poles a m j y' (X + wide m ^ j • unit c) s := by
      refine poles_same (h.mono (fun k => ?_) fun k => ?_) <;>
      · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ,rad_others]
        split_ifs <;> omega
    rw [e1,e2,e3]

theorem twist_same (h : Same (X - rad univ (span m j))
    (X + wide m ^ j • unit c + rad univ (span m j)) y y') :
    twist a m j c y X = twist a m j c y' X := by
  have p := (pow_pos (wide_pos m) j).le
  have e1 : spin a m j y X = spin a m j y' X := by
    refine spin_same (h.mono (fun k => ?_) fun k => ?_) <;>
    · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ]
      (try split_ifs) <;> omega
  have e2 : spin a m j y (X + wide m ^ j • unit c) = spin a m j y' (X + wide m ^ j • unit c) := by
    refine spin_same (h.mono (fun k => ?_) fun k => ?_) <;>
    · simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ]
      (try split_ifs) <;> omega
  rw [twist,twist,e1,e2,frame_same h]

end

/-! ## Families of lines -/

theorem box_ends (c : Axis) (l r : ℤ) (X : Axis → ℤ) :
    X c - r ≤ (X - rad univ r) c ∧ (X + l • unit c + rad univ r) c ≤ X c + l + r := by
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_at,rad_univ,ite_true,mul_one]
  exact ⟨le_rfl,le_rfl⟩

theorem _root_.Theory.WilsonTwist.hub_beam (m j : ℕ) (c : Axis) :
    Beam (N := N) c (wide m ^ j) (span m j) (hub m j c) where
  cont X := hub_cont m j X c
  gauge h y X := cord_regauge univ m j y X c h
  move Z y X := cord_shift univ m j y X Z c
  turn y X := cord_reflect_same univ m j y X c
  near X := ⟨_,_,(box_ends c (wide m ^ j) _ X).1,(box_ends c (wide m ^ j) _ X).2,
    fun _ _ h => cord_same h⟩

theorem _root_.Theory.WilsonTwist.twist_beam (a : Axis) (m j : ℕ) (c : Axis) :
    Beam (N := N) c (wide m ^ j) (span m j) (twist a m j c) where
  cont X := twist_cont a m j X c
  gauge h y X := by
    rw [twist,spin_regauge,frame_regauge,spin_regauge,twist]
    group
  move Z y X := by
    rw [twist,spin_shift,frame_shift,spin_shift,twist,add_right_comm X _ Z]
  turn y X := by
    rw [twist,spin_reflect,frame_reflect,spin_reflect,twist,negate_add,negate_smul,negate_unit_self,
      smul_neg,← sub_eq_add_neg,sub_add_cancel]
    group
  near X := ⟨_,_,(box_ends c (wide m ^ j) _ X).1,(box_ends c (wide m ^ j) _ X).2,
    fun _ _ h => twist_same h⟩

end
end Theory.WilsonTwistStep
