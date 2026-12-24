import math.WilsonMeshBox

/-!
# Two fields in one gauge

Let w and x be two fields of unitary matrices. `ties A m w x 1 j` compares the frames of the two
fields at the sites of level j. `follow A m w x j` are the lines of level j of w, seen in the frames
of x. They can be computed level by level: `step ψ τ` is the block average of ψ, seen in the frame
of τ, and it uses only the lines of the level before.
-/

set_option autoImplicit false

namespace Theory.WilsonMesh
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (A : Finset Axis) (m : ℕ)
  (ψ τ w x : Cell → Uni N)

/-- The block averages of ψ in the frame of τ. -/
def step : Cell → Uni N := regauge (fun y => (tie A m ψ τ (fun _ => 1) y)⁻¹) (knit A m ψ)

/-- The lines of w in the frames of x. -/
def follow : ℕ → Cell → Uni N
  | 0 => w
  | j+1 => step A m (follow j) (knits A m j x)

theorem step_apply (e : Cell) : step A m ψ τ e =
    (tie A m ψ τ (fun _ => 1) e.1)⁻¹ * knit A m ψ e * tie A m ψ τ (fun _ => 1) (e.1 + unit e.2) := by
  rw [step,regauge_apply,inv_inv]

theorem step_self : step A m τ τ = knit A m τ := by
  funext e
  rw [step_apply,tie_self,tie_self,inv_one,one_mul,mul_one]

theorem step_regauge (h : (Axis → ℤ) → Uni N) : step A m (regauge h ψ) (regauge h τ) =
    regauge (fun y => h (wide m • y)) (step A m ψ τ) := by
  have t (y : Axis → ℤ) : tie A m (regauge h ψ) (regauge h τ) (fun _ => 1) y =
      h (wide m • y) * tie A m ψ τ (fun _ => 1) y * (h (wide m • y))⁻¹ := by
    have a := tie_regauge A m ψ τ (fun _ => 1) h h y
    simpa only [mul_one,mul_inv_cancel] using a
  funext e
  rw [step_apply,regauge_apply,step_apply,t,t,knit_regauge,regauge_apply]
  group

theorem step_shift (v : Axis → ℤ) :
    step A m (shift (wide m • v) ψ) (shift (wide m • v) τ) = shift v (step A m ψ τ) := by
  funext e
  have t (y : Axis → ℤ) : tie A m (shift (wide m • v) ψ) (shift (wide m • v) τ) (fun _ => 1) y =
      tie A m ψ τ (fun _ => 1) (y + v) := tie_shift A m ψ τ (fun _ => 1) v y
  rw [step_apply,t,t,knit_shift]
  change _ = step A m ψ τ (e.1 + v,e.2)
  rw [step_apply,add_right_comm]
  rfl

/-- The lines of w are the lines `follow` in a different gauge. -/
theorem knits_follow (j : ℕ) :
    knits A m j w = regauge (ties A m w x (fun _ => 1) j) (follow A m w x j) := by
  induction j with
  | zero =>
    funext e
    rw [regauge_apply,ties,follow,knits,one_mul,inv_one,mul_one]
  | succ j ih =>
    have t (y : Axis → ℤ) : ties A m w x (fun _ => 1) (j+1) y =
        ties A m w x (fun _ => 1) j (wide m • y) *
          tie A m (follow A m w x j) (knits A m j x) (fun _ => 1) y := by
      have a := tie_regauge A m (follow A m w x j) (knits A m j x) (fun _ => 1)
        (ties A m w x (fun _ => 1) j) (fun _ => 1) y
      have o : regauge (fun _ => 1) (knits A m j x) = knits A m j x := by
        funext e
        rw [regauge_apply,one_mul,inv_one,mul_one]
      simp only [mul_one,inv_one,o,← ih] at a
      exact a
    funext e
    rw [knits,regauge_apply,t,t,follow,step_apply]
    conv_lhs => rw [ih,knit_regauge,regauge_apply]
    group

theorem follow_self (j : ℕ) : follow A m x x j = knits A m j x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [follow,ih,step_self,knits]

theorem follow_regauge (h : (Axis → ℤ) → Uni N) (j : ℕ) :
    follow A m (regauge h w) (regauge h x) j =
      regauge (fun y => h (wide m ^ j • y)) (follow A m w x j) := by
  induction j with
  | zero => simp only [follow,pow_zero,one_smul]
  | succ j ih =>
    rw [follow,ih,knits_regauge,step_regauge,follow]
    simp only [smul_smul,← pow_succ]

theorem follow_shift (v : Axis → ℤ) (j : ℕ) :
    follow A m (shift (wide m ^ j • v) w) (shift (wide m ^ j • v) x) j =
      shift v (follow A m w x j) := by
  induction j generalizing v with
  | zero => simp only [follow,pow_zero,one_smul]
  | succ j ih => rw [follow,pow_succ,mul_smul,ih,knits_shift,step_shift,follow]

/-! ## Locality and continuity -/

section
variable {A m ψ τ w x} {ψ' τ' w' x' : Cell → Uni N}

theorem knit_same {e : Cell} (h : Same (wide m • e.1 - rad A m)
    (wide m • (e.1 + unit e.2) + rad A m) ψ ψ') : knit A m ψ e = knit A m ψ' e :=
  mid_congr zero_brick fun _ hb => strand_same (A := A) h hb

theorem tie_same {v : Axis → ℤ} {k k' : (Axis → ℤ) → Uni N}
    (h : Same (wide m • v - rad A m) (wide m • v + rad A m) ψ ψ')
    (h' : Same (wide m • v - rad A m) (wide m • v + rad A m) τ τ')
    (hk : ∀ z, wide m • v - rad A m ≤ z → z ≤ wide m • v + rad A m → k z = k' z) :
    tie A m ψ τ k v = tie A m ψ' τ' k' v :=
  mid_congr zero_brick fun _ hb => rung_same (A := A) h h' hk hb

theorem step_same {e : Cell} (h : Same (wide m • e.1 - rad A m)
      (wide m • (e.1 + unit e.2) + rad A m) ψ ψ')
    (h' : Same (wide m • e.1 - rad A m) (wide m • (e.1 + unit e.2) + rad A m) τ τ') :
    step A m ψ τ e = step A m ψ' τ' e := by
  have a : wide m • e.1 + rad A m ≤ wide m • (e.1 + unit e.2) + rad A m := by
    refine add_le_add_left ?_ _
    rw [smul_add]
    exact le_add_of_nonneg_right (zsmul_nonneg (unit_nonneg _) (wide_pos m).le)
  have b : wide m • e.1 - rad A m ≤ wide m • (e.1 + unit e.2) - rad A m := by
    refine sub_le_sub_right ?_ _
    rw [smul_add]
    exact le_add_of_nonneg_right (zsmul_nonneg (unit_nonneg _) (wide_pos m).le)
  rw [step_apply,step_apply,knit_same h,tie_same (h.mono le_rfl a) (h'.mono le_rfl a) fun _ _ _ => rfl,
    tie_same (h.mono b le_rfl) (h'.mono b le_rfl) fun _ _ _ => rfl]

theorem follow_same {j : ℕ} {e : Cell} (h : Same (low A m j e.1) (high A m j (e.1 + unit e.2)) w w')
    (h' : Same (low A m j e.1) (high A m j (e.1 + unit e.2)) x x') :
    follow A m w x j e = follow A m w' x' j e := by
  induction j generalizing e with
  | zero =>
    have a := knits_same (j := 0) h
    exact a
  | succ j ih =>
    refine step_same (A := A) (fun f hf => ih ?_ ?_) fun f hf => knits_same ?_
    · exact h.mono (low_le j hf.1) (le_high j hf.2)
    · exact h'.mono (low_le j hf.1) (le_high j hf.2)
    · exact h'.mono (low_le j hf.1) (le_high j hf.2)

end

section
variable {X : Type*} [TopologicalSpace X] {f f' : X → Cell → Uni N}

theorem step_cont (hf : Continuous f) (hf' : Continuous f') :
    Continuous fun p => step A m (f p) (f' p) := by
  refine continuous_pi fun e => ?_
  have t := tie_cont A m hf hf' (k := fun _ _ => 1) continuous_const
  simp only [step_apply]
  exact ((((continuous_apply _).comp t).inv).mul
    ((continuous_apply e).comp ((knit_cont A m).comp hf))).mul ((continuous_apply _).comp t)

theorem follow_cont (hf : Continuous f) (hf' : Continuous f') (j : ℕ) :
    Continuous fun p => follow A m (f p) (f' p) j := by
  induction j with
  | zero => exact hf
  | succ j ih => exact step_cont A m ih ((knits_cont A m j).comp hf')

end

end
end Theory.WilsonMesh
