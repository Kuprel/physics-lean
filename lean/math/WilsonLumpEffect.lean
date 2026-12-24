import math.WilsonLumpStep
import math.WilsonLumpRun
import math.WilsonBumpEffect
/-!
# The effect of a changed link on the averages of all levels, in the normalised norms

`advance` is the recursion for a small change with the gauges included. One link of a field is multiplied by g or by
g⁻¹. The first differences of the lines of level J are at most θ^J a + `rests`, and the second differences are at most
(θ^J a)² + `seconds`, where θ = `ratio A m` and a is the norm of g - 1 (`effect`). The numbers `rests` and `seconds`
are defined by the recursion of `advance`; they are estimated only after the integration, since a product costs one
level of the norm.
-/

set_option autoImplicit false

namespace Theory.WilsonLump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh
open Theory.WilsonBump hiding level level_zero
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonBendLevel
open scoped Matrix BigOperators
noncomputable section

section
variable {θ C c κ n₁ n₂ ρ ρ₁ ρ₂ s s₁ ζ₁ ζ₂ : ℝ}

/-- The change of the gauge is a part of the error of the first differences. -/
theorem first_error (θ0 : 0 ≤ θ) (C0 : 0 ≤ C) (c0 : 0 ≤ c) (κ0 : 0 ≤ κ) (n0 : 0 ≤ n₁) (ρ0 : 0 ≤ ρ₁) (ζ0 : 0 ≤ ζ₁) :
    θ * ρ + C * (c * ζ₁ * (n₁ + ρ₁)) + 4 * (κ * (c * ζ₁)) * (θ * n₁) ≤
      θ * ρ + (C * c + C + 4 * κ * c * θ + 2 * κ * c * θ^2) * (ζ₁ * (n₁ + ρ₁)) := by
  have x : 0 ≤ (C + 2 * κ * c * θ^2) * (ζ₁ * (n₁ + ρ₁)) := by positivity
  have y : 0 ≤ 4 * κ * c * θ * (ζ₁ * ρ₁) := by positivity
  linarith only [x,y]

/-- The change of the gauge is a part of the error of the second differences. -/
theorem second_error (θ0 : 0 ≤ θ) (C0 : 0 ≤ C) (c0 : 0 ≤ c) (κ0 : 0 ≤ κ) (n0 : 0 ≤ n₁) (n0' : 0 ≤ n₂) (ρ0 : 0 ≤ ρ₁)
    (ρ0' : 0 ≤ ρ₂) (s0 : 0 ≤ s₁) (ζ0 : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    θ * s + C * (c * ζ₁ * s₁ + c * ζ₂ * (n₂ + ρ₂)^2 + (n₁ + ρ₁) * ρ₁) + 2 * (κ * (c * ζ₁)) * (θ * n₂)^2 ≤
      θ * s + (C * c + C + 4 * κ * c * θ + 2 * κ * c * θ^2) *
        (ζ₁ * s₁ + ζ₂ * (n₂ + ρ₂)^2 + (n₁ + ρ₁) * ρ₁) := by
  have ζ0' := ζ0.trans hζ
  have x : ζ₁ * n₂^2 ≤ ζ₂ * (n₂ + ρ₂)^2 :=
    mul_le_mul hζ (pow_le_pow_left₀ n0' (le_add_of_nonneg_right ρ0') 2) (sq_nonneg _) ζ0'
  have x' := mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 2 * κ * c * θ^2)
  have y : 0 ≤ (C + 4 * κ * c * θ) * (ζ₁ * s₁ + ζ₂ * (n₂ + ρ₂)^2) := by positivity
  have z : 0 ≤ (C * c + 4 * κ * c * θ + 2 * κ * c * θ^2) * ((n₁ + ρ₁) * ρ₁) := by positivity
  have t : 0 ≤ 2 * κ * c * θ^2 * (ζ₁ * s₁) := by positivity
  linarith only [x',y,z,t]

end

/-- **The recursion with the gauges.** On each level the three fields are written in the gauge in which the transports
of the averaged field τ from the changed site along the axes are 1. If they form a `Lump` at the site p with the sizes
n, ρ, s, then the fields of the next level form a `Lump` at the site p' to whose block p belongs. Its sizes are the
old ones times `ratio A m` up to errors with the factor `ruffle` and an error n ρ, which are taken one or two levels
higher. -/
theorem advance [Extra] (A : Finset Axis) {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {u v w τ : Cell → Uni N} {K : Matrix N N ℂ}
      {r : Cell → ℝ} {p p' : Axis → ℤ} {n ρ s : ℕ → ℝ}, p - wide m • p' ∈ brick A m →
      Monotone n → Monotone ρ → Monotone s →
      Lump A p (regauge (comb τ p) u) (regauge (comb τ p) v) (regauge (comb τ p) w) K r n ρ s →
      ∃ K' r', Lump A p' (regauge (comb (knit A m τ) p') (step A m u τ))
        (regauge (comb (knit A m τ) p') (step A m v τ)) (regauge (comb (knit A m τ) p') (step A m w τ)) K' r'
        (fun q => ratio A m * n q)
        (fun q => ratio A m * ρ q + C * (ruffle (q+1) A (9*m+4) p τ u v w * (n (q+1) + ρ (q+1))))
        (fun q => ratio A m * s q + C * (ruffle (q+1) A (9*m+4) p τ u v w * s (q+1) +
          ruffle (q+2) A (9*m+4) p τ u v w * (n (q+2) + ρ (q+2))^2 + (n (q+1) + ρ (q+1)) * ρ (q+1))) := by
  obtain ⟨C,C0,go⟩ := one_step A hm
  let c : ℝ := reach_bound (9*m+4)
  have c0 : 0 ≤ c := by unfold c reach_bound; positivity
  let κ : ℝ := drift m
  have κ0 : 0 ≤ κ := drift_nonneg
  have θ0 : 0 ≤ ratio A m := ratio_nonneg
  refine ⟨C * c + C + 4 * κ * c * ratio A m + 2 * κ * c * ratio A m^2,by positivity,?_⟩
  intro N _ _ _ u v w τ K r p p' n ρ s hp hn hρ hs h
  let ζ : ℕ → ℝ := fun q => ruffle q A (9*m+4) p τ u v w
  have ζ0 (q : ℕ) : 0 ≤ ζ q := ruffle_nonneg
  have ζm : Monotone ζ := ruffle_mono
  let g := comb τ p
  have region (q : ℕ) (e : Cell) (h1 : e.2 ∈ A) (h2 : e.1 - wide m • p' ∈ brick A (8*m+4)) :
      level q (((regauge g u e : Uni N) : Matrix N N ℂ) - 1) ≤ c * ζ q ∧
        level q (((regauge g v e : Uni N) : Matrix N N ℂ) - 1) ≤ c * ζ q ∧
        level q (((regauge g w e : Uni N) : Matrix N N ℂ) - 1) ≤ c * ζ q ∧
        level q (((regauge g τ e : Uni N) : Matrix N N ℂ) - 1) ≤ c * ζ q := by
    have hz : e.1 - p ∈ brick A (9*m+4) := by
      rw [mem_brick] at hp h2 ⊢
      intro i
      have a := hp i
      have b := h2 i
      rw [Pi.sub_apply] at a b ⊢
      split_ifs at a b ⊢ <;> push_cast at * <;> omega
    have k := close_level (q := q) (p := p) (τ := τ) (u := u) (v := v) (w := w) hz h1
    rwa [add_sub_cancel] at k
  obtain ⟨r',b⟩ := go hp h (fun q => mul_nonneg c0 (ζ0 q)) (fun _ _ k => mul_le_mul_of_nonneg_left (ζm k) c0)
    hn hρ hs region
  have b' := b.regauge (k := fun y => comb (knit A m τ) p' y * (g (wide m • y))⁻¹) (ε := fun q => κ * (c * ζ q))
    fun q b hb => comb_turn (mul_nonneg c0 (ζ0 q)) (fun e h1 h2 => (region q e h1 h2).2.2.2) hb
  -- the two changes of the gauge together are the change to the gauge of the next level
  have back (x : Cell → Uni N) : regauge (fun y => comb (knit A m τ) p' y * (g (wide m • y))⁻¹)
      (step A m (regauge g x) (regauge g τ)) = regauge (comb (knit A m τ) p') (step A m x τ) := by
    rw [step_regauge,WilsonCharge.regauge_regauge]
    simp only [inv_mul_cancel_right]
  rw [back,back,back] at b'
  exact ⟨_,r',b'.mono (fun _ => le_rfl)
    (fun q => first_error θ0 C0 c0 κ0 (h.n0 _) (h.ρ0 _) (ζ0 _))
    (fun q => second_error θ0 C0 c0 κ0 (h.n0 _) (h.n0 _) (h.ρ0 _) (h.ρ0 _) (h.s0 _) (ζ0 _) (ζm (Nat.le_succ _)))⟩

/-- The lines of level j form a change near one site, and its sizes satisfy the recursion. -/
theorem lump_chain [Extra] {A : Finset Axis} {m : ℕ} {C : ℝ} (C0 : 0 ≤ C) {N : Type} [Fintype N] [DecidableEq N]
    [Nonempty N] (adv : ∀ {u v w τ : Cell → Uni N} {K : Matrix N N ℂ}
      {r : Cell → ℝ} {p p' : Axis → ℤ} {n ρ s : ℕ → ℝ}, p - wide m • p' ∈ brick A m →
      Monotone n → Monotone ρ → Monotone s →
      Lump A p (regauge (comb τ p) u) (regauge (comb τ p) v) (regauge (comb τ p) w) K r n ρ s →
      ∃ K' r', Lump A p' (regauge (comb (knit A m τ) p') (step A m u τ))
        (regauge (comb (knit A m τ) p') (step A m v τ)) (regauge (comb (knit A m τ) p') (step A m w τ)) K' r'
        (fun q => ratio A m * n q)
        (fun q => ratio A m * ρ q + C * (ruffle (q+1) A (9*m+4) p τ u v w * (n (q+1) + ρ (q+1))))
        (fun q => ratio A m * s q + C * (ruffle (q+1) A (9*m+4) p τ u v w * s (q+1) +
          ruffle (q+2) A (9*m+4) p τ u v w * (n (q+2) + ρ (q+2))^2 + (n (q+1) + ρ (q+1)) * ρ (q+1))))
    {u v w τ : Cell → Uni N} {g : Uni N} {l : Cell} (hl : l.2 ∈ A) (hp : ∀ c ∉ A, l.1 c = 0) (hu : u l = τ l)
    (hv : v l = τ l * g) (hw : w l = τ l * g⁻¹) (ho : ∀ e, e ≠ l → v e = u e ∧ w e = u e) (j : ℕ) :
    ∃ K r, Lump A (home m j l.1) (regauge (comb (knits A m j τ) (home m j l.1)) (follow A m u τ j))
      (regauge (comb (knits A m j τ) (home m j l.1)) (follow A m v τ j))
      (regauge (comb (knits A m j τ) (home m j l.1)) (follow A m w τ j)) K r
      (fun q => ratio A m^j * level q ((g : Matrix N N ℂ) - 1))
      (rests (ratio A m) C (fun q => level q ((g : Matrix N N ℂ) - 1)) (unrest A m l.1 τ u v w) j)
      (seconds (ratio A m) C (fun q => level q ((g : Matrix N N ℂ) - 1)) (unrest A m l.1 τ u v w) j) := by
  have θ0 : 0 ≤ ratio A m := ratio_nonneg
  have a0 (q : ℕ) : 0 ≤ level q ((g : Matrix N N ℂ) - 1) := level_nonneg _ _
  have am : Monotone fun q => level q ((g : Matrix N N ℂ) - 1) := fun _ _ h => level_mono _ h
  have ζ0 (i q : ℕ) : 0 ≤ unrest A m l.1 τ u v w i q := ruffle_nonneg
  have ζm (i : ℕ) : Monotone (unrest A m l.1 τ u v w i) := ruffle_mono
  induction j with
  | zero =>
    obtain ⟨K,r,b⟩ := start_lump (u := u) (v := v) (w := w) (τ := τ) hl hu hv hw ho
    exact ⟨K,r,b.mono (fun q => by rw [pow_zero,one_mul]) (fun q => le_rfl) fun q => le_rfl⟩
  | succ j ih =>
    obtain ⟨K,r,b⟩ := ih
    obtain ⟨K',r',b'⟩ := adv (home_block hp j) (fun _ _ h => mul_le_mul_of_nonneg_left (am h) (pow_nonneg θ0 j))
      (rests_mono θ0 C0 a0 ζ0 am ζm j) (seconds_mono θ0 C0 a0 ζ0 am ζm j) b
    exact ⟨K',r',b'.mono (fun q => by rw [pow_succ]; linarith only) (fun q => le_rfl) fun q => le_rfl⟩

/-- **The effect of a changed link.** One link of the field u is multiplied by g (field v) or by g⁻¹ (field w). For
the lines of level J the first differences v - u and w - u are at most θ^J |g - 1| + `rests`, and the second
difference v + w - 2u is at most (θ^J |g - 1|)² + `seconds`, where θ = `ratio A m`. The lines away from the changed
link do not change. -/
theorem effect [Extra] (A : Finset Axis) {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {u v w τ : Cell → Uni N} {g : Uni N} {l : Cell},
      l.2 ∈ A → (∀ c ∉ A, l.1 c = 0) → u l = τ l → v l = τ l * g → w l = τ l * g⁻¹ →
      (∀ e, e ≠ l → v e = u e ∧ w e = u e) → ∀ (J : ℕ) {e : Cell}, e.2 ∈ A →
      (∀ q, level q ((follow A m v τ J e : Matrix N N ℂ) - (follow A m u τ J e : Matrix N N ℂ)) ≤
        ratio A m^J * level q ((g : Matrix N N ℂ) - 1) +
          rests (ratio A m) C (fun q => level q ((g : Matrix N N ℂ) - 1)) (unrest A m l.1 τ u v w) J q) ∧
      (∀ q, level q ((follow A m w τ J e : Matrix N N ℂ) - (follow A m u τ J e : Matrix N N ℂ)) ≤
        ratio A m^J * level q ((g : Matrix N N ℂ) - 1) +
          rests (ratio A m) C (fun q => level q ((g : Matrix N N ℂ) - 1)) (unrest A m l.1 τ u v w) J q) ∧
      (∀ q, level q ((follow A m v τ J e : Matrix N N ℂ) + (follow A m w τ J e : Matrix N N ℂ) -
          (2:ℝ) • (follow A m u τ J e : Matrix N N ℂ)) ≤
        (ratio A m^J * level (q+1) ((g : Matrix N N ℂ) - 1))^2 +
          seconds (ratio A m) C (fun q => level q ((g : Matrix N N ℂ) - 1)) (unrest A m l.1 τ u v w) J q) ∧
      (e ∉ near A (home m J l.1) → follow A m v τ J e = follow A m u τ J e ∧
        follow A m w τ J e = follow A m u τ J e) := by
  obtain ⟨C,C0,adv⟩ := advance A hm
  refine ⟨C,C0,?_⟩
  intro N _ _ _ u v w τ g l hl hp hu hv hw ho J e he
  obtain ⟨K,r,b⟩ := lump_chain C0 adv hl hp hu hv hw ho J
  refine ⟨fun q => ?_,fun q => ?_,fun q => ?_,fun hn => ?_⟩
  · have k := b.up_le q he
    rwa [gauge_gap] at k
  · have k := b.down_le q he
    rwa [gauge_gap] at k
  · have k := b.bend_le q he
    rwa [gauge_bend] at k
  · obtain ⟨o1,o2,-⟩ := b.out e he hn
    simp only [regauge_apply] at o1 o2
    exact ⟨mul_left_cancel (mul_right_cancel o1),mul_left_cancel (mul_right_cancel o2)⟩

end
end Theory.WilsonLump
