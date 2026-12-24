import math.WilsonMesh

/-!
# Locality of the block averages

The line of level j from B^j y to B^j(y + e_c) depends only on the links whose distance from the
segment between these two sites is at most (B^j-1)/2, in the directions of the average
(`knits_same`). The averaged maps between two fields depend only on the links near the site
(`ties_same`). All these functions are continuous.
-/

set_option autoImplicit false

namespace Theory.WilsonMesh
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit
noncomputable section

section
variable [Extra] {A : Finset Axis} {m : ℕ}

/-- The half side r in the directions of A. -/
def rad (A : Finset Axis) (r : ℤ) : Axis → ℤ := fun c => if c ∈ A then r else 0

theorem rad_nonneg {r : ℤ} (h : 0 ≤ r) : 0 ≤ rad A r := fun c => by
  unfold rad
  split_ifs
  · exact h
  · exact le_rfl

theorem rad_add (r s : ℤ) : rad A (r+s) = rad A r + rad A s := by
  funext c
  simp only [rad,Pi.add_apply]
  split_ifs <;> simp

theorem rad_smul (n r : ℤ) : rad A (n*r) = n • rad A r := by
  funext c
  simp only [rad,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp

theorem brick_rad {b : Axis → ℤ} (h : b ∈ brick A m) : -rad A m ≤ b ∧ b ≤ rad A m := by
  rw [mem_brick] at h
  refine ⟨fun c => ?_,fun c => ?_⟩ <;> have := h c <;> simp only [rad,Pi.neg_apply] <;>
    split_ifs at this ⊢ <;> omega

omit [Extra] in
theorem wide_pos (m : ℕ) : 0 < wide m := by unfold wide; omega

theorem unit_nonneg (c : Axis) : (0 : Axis → ℤ) ≤ unit c := fun i => by
  by_cases j : i = c
  · subst j; simp [unit]
  · simp [unit,j]

/-- The distance which level j reaches: (B^j-1)/2. -/
def span (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => span m j + wide m ^ j * m

omit [Extra] in
theorem span_eq (m j : ℕ) : 2 * span m j + 1 = wide m ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : wide m ^ (j+1) = wide m ^ j * (2*m+1) := pow_succ _ _
    rw [e,span]
    linarith only [ih]

omit [Extra] in
theorem span_nonneg (m j : ℕ) : 0 ≤ span m j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact add_nonneg ih (mul_nonneg (pow_pos (wide_pos m) j).le (Nat.cast_nonneg m))

/-- The lower end of the brick of links on which a line depends. -/
def low (A : Finset Axis) (m j : ℕ) (y : Axis → ℤ) : Axis → ℤ :=
  wide m ^ j • y - rad A (span m j)

/-- The upper end of this brick. -/
def high (A : Finset Axis) (m j : ℕ) (y : Axis → ℤ) : Axis → ℤ :=
  wide m ^ j • y + rad A (span m j)

theorem low_le (j : ℕ) {y z : Axis → ℤ} (h : wide m • y - rad A m ≤ z) :
    low A m (j+1) y ≤ low A m j z := by
  have p := (pow_pos (wide_pos m) j).le
  have a : wide m ^ j • (wide m • y - rad A m) ≤ wide m ^ j • z := zsmul_le_zsmul_right p h
  rw [smul_sub,smul_smul,← pow_succ,← rad_smul] at a
  rw [low,low,span,rad_add]
  exact (sub_add_eq_sub_sub_swap _ _ _).trans_le (sub_le_sub_right a _)

theorem le_high (j : ℕ) {y z : Axis → ℤ} (h : z ≤ wide m • y + rad A m) :
    high A m j z ≤ high A m (j+1) y := by
  have p := (pow_pos (wide_pos m) j).le
  have a : wide m ^ j • z ≤ wide m ^ j • (wide m • y + rad A m) := zsmul_le_zsmul_right p h
  rw [smul_add,smul_smul,← pow_succ,← rad_smul] at a
  rw [high,high,span,rad_add]
  refine (add_le_add_left a _).trans_eq ?_
  abel

end

section
variable [Extra] {H : Type} [Group H] {A : Finset Axis} {m : ℕ} {x y x' y' : Cell → H}

theorem strand_same {e : Cell} (h : Same (wide m • e.1 - rad A m)
    (wide m • (e.1 + unit e.2) + rad A m) x y) {b : Axis → ℤ} (hb : b ∈ brick A m) :
    strand m x e b = strand m y e b := by
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad A (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
  have u0 : (0 : Axis → ℤ) ≤ wide m • unit e.2 := zsmul_nonneg (unit_nonneg _) (wide_pos m).le
  have a1 : wide m • e.1 - rad A m ≤ wide m • e.1 := sub_le_self _ r0
  have a2 : wide m • e.1 ≤ wide m • (e.1 + unit e.2) := by
    rw [smul_add]
    exact le_add_of_nonneg_right u0
  have a3 : wide m • (e.1 + unit e.2) ≤ wide m • (e.1 + unit e.2) + rad A m :=
    le_add_of_nonneg_right r0
  have c1 : wide m • e.1 - rad A m ≤ wide m • e.1 + b := by
    rw [sub_eq_add_neg]
    exact add_le_add_right b1 _
  have c2 : wide m • e.1 + b ≤ wide m • (e.1 + unit e.2) + rad A m := add_le_add a2 b2
  have c3 : wide m • e.1 - rad A m ≤ wide m • (e.1 + unit e.2) + b := by
    rw [sub_eq_add_neg]
    exact add_le_add a2 b1
  have c4 : wide m • (e.1 + unit e.2) + b ≤ wide m • (e.1 + unit e.2) + rad A m :=
    add_le_add_right b2 _
  have t : wide m • e.1 + b + wide m • unit e.2 = wide m • (e.1 + unit e.2) + b := by
    rw [smul_add,add_right_comm]
  rw [strand,strand,way_same h a1 (a2.trans a3) c1 c2,way_same h (a1.trans a2) a3 c3 c4,
    leg_same h c1 c2 (by rw [t]; exact c3) (by rw [t]; exact c4)]

theorem rung_same {v : Axis → ℤ} {k k' : (Axis → ℤ) → H}
    (h : Same (wide m • v - rad A m) (wide m • v + rad A m) x y)
    (h' : Same (wide m • v - rad A m) (wide m • v + rad A m) x' y')
    (hk : ∀ z, wide m • v - rad A m ≤ z → z ≤ wide m • v + rad A m → k z = k' z)
    {b : Axis → ℤ} (hb : b ∈ brick A m) : rung m x x' k v b = rung m y y' k' v b := by
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad A (m:ℤ) := rad_nonneg (Nat.cast_nonneg m)
  have a1 : wide m • v - rad A m ≤ wide m • v := sub_le_self _ r0
  have a3 : wide m • v ≤ wide m • v + rad A m := le_add_of_nonneg_right r0
  have c1 : wide m • v - rad A m ≤ wide m • v + b := by
    rw [sub_eq_add_neg]
    exact add_le_add_right b1 _
  have c2 : wide m • v + b ≤ wide m • v + rad A m := add_le_add_right b2 _
  rw [rung,rung,way_same h a1 a3 c1 c2,way_same h' a1 a3 c1 c2,hk _ c1 c2]

end

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ}
  {x y x' y' : Cell → Uni N}

/-- **Locality of the lines.** -/
theorem knits_same {j : ℕ} {e : Cell} (h : Same (low A m j e.1) (high A m j (e.1 + unit e.2)) x y) :
    knits A m j x e = knits A m j y e := by
  induction j generalizing e with
  | zero =>
    have r0 : rad A 0 = 0 := funext fun c => by simp [rad]
    refine h e ⟨?_,?_⟩
    · simp only [low,span,pow_zero,one_smul,r0,sub_zero]
      exact le_rfl
    · simp only [high,span,pow_zero,one_smul,r0,add_zero]
      exact le_rfl
  | succ j ih =>
    refine mid_congr zero_brick fun b hb => strand_same (A := A) (fun f hf => ih ?_) hb
    exact h.mono (low_le j hf.1) (le_high j hf.2)

/-- Locality of the averaged maps. -/
theorem ties_same {j : ℕ} {v : Axis → ℤ} {k k' : (Axis → ℤ) → Uni N}
    (h : Same (low A m j v) (high A m j v) x y) (h' : Same (low A m j v) (high A m j v) x' y')
    (hk : ∀ z, low A m j v ≤ z → z ≤ high A m j v → k z = k' z) :
    ties A m x x' k j v = ties A m y y' k' j v := by
  induction j generalizing v with
  | zero =>
    have r0 : rad A 0 = 0 := funext fun c => by simp [rad]
    refine hk v ?_ ?_
    · simp only [low,span,pow_zero,one_smul,r0,sub_zero]
      exact le_rfl
    · simp only [high,span,pow_zero,one_smul,r0,add_zero]
      exact le_rfl
  | succ j ih =>
    refine mid_congr zero_brick fun b hb => rung_same (A := A) (fun f hf => ?_) (fun f hf => ?_)
      (fun z z1 z2 => ?_) hb
    · exact knits_same (h.mono (low_le j hf.1) (le_high j hf.2))
    · exact knits_same (h'.mono (low_le j hf.1) (le_high j hf.2))
    · exact ih (h.mono (low_le j z1) (le_high j z2)) (h'.mono (low_le j z1) (le_high j z2))
        fun w w1 w2 => hk w ((low_le j z1).trans w1) (w2.trans (le_high j z2))

end

/-! ## Continuity -/

section
variable [Extra] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (m : ℕ)

theorem strand_cont (e : Cell) (b : Axis → ℤ) : Continuous fun x : Cell → H => strand m x e b := by
  unfold strand
  exact ((way_cont _ _).mul (leg_cont _ _ _)).mul (way_cont _ _).inv

theorem rung_cont {X : Type*} [TopologicalSpace X] {f f' : X → Cell → H} {k : X → (Axis → ℤ) → H}
    (hf : Continuous f) (hf' : Continuous f') (hk : Continuous k) (y b : Axis → ℤ) :
    Continuous fun p => rung m (f p) (f' p) (k p) y b := by
  unfold rung
  exact (((way_cont _ _).comp hf).mul ((continuous_apply _).comp hk)).mul
    ((way_cont _ _).comp hf').inv

end

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (A : Finset Axis) (m : ℕ)

theorem knit_cont : Continuous (knit (N := N) A m) :=
  continuous_pi fun e => mid_cont fun b => strand_cont m e b

theorem knits_cont (j : ℕ) : Continuous (knits (N := N) A m j) := by
  induction j with
  | zero => exact continuous_id
  | succ j ih => exact (knit_cont A m).comp ih

variable {X : Type*} [TopologicalSpace X] {f f' : X → Cell → Uni N} {k : X → (Axis → ℤ) → Uni N}

theorem tie_cont (hf : Continuous f) (hf' : Continuous f') (hk : Continuous k) :
    Continuous fun p => tie A m (f p) (f' p) (k p) :=
  continuous_pi fun y => mid_cont fun b => rung_cont m hf hf' hk y b

theorem ties_cont (hf : Continuous f) (hf' : Continuous f') (hk : Continuous k) (j : ℕ) :
    Continuous fun p => ties A m (f p) (f' p) (k p) j := by
  induction j with
  | zero => exact hk
  | succ j ih => exact tie_cont A m ((knits_cont A m j).comp hf) ((knits_cont A m j).comp hf') ih

end

end
end Theory.WilsonMesh
