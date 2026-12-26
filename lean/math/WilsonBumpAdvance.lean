import math.WilsonBumpRun
import math.WilsonCharge

/-!
# From the gauge of one level to the gauge of the next level

`advance` is the recursion for a small change with the gauges included: on each level the three fields
are written in the gauge in which the transports of the averaged field τ from the changed site along
the axes are 1.
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ}

/-- The links used by the lines near the site p'. -/
theorem reach_three {p' : Axis → ℤ} {e f : Cell} (h : Within (p' - rad A 3) (p' + rad A 3) e)
    (hf : Within (wide m • e.1 - rad A m) (wide m • (e.1 + unit e.2) + rad A m) f) :
    f.2 ∈ A ∧ f.1 - wide m • p' ∈ brick A (8*m+4) := by
  have lo (i : Axis) : p' i - (if i ∈ A then 3 else 0) ≤ e.1 i := by
    have a := h.1 i
    simp only [rad,Pi.sub_apply] at a
    exact a
  have hi (i : Axis) : e.1 i + (if i = e.2 then 1 else 0) ≤ p' i + if i ∈ A then 3 else 0 := by
    have a := h.2 i
    simp only [rad,Pi.add_apply,unit_apply] at a
    exact a
  have out (i : Axis) (k : i ∉ A) : e.1 i = p' i ∧ i ≠ e.2 := by
    have a := lo i
    have b := hi i
    rw [ite_eq_right k] at a b
    split_ifs at b with j
    · omega
    · exact ⟨by omega,j⟩
  have z (i : Axis) (k : i ∉ A) : f.1 i = wide m * p' i ∧ i ≠ f.2 := by
    have a := within_low hf i
    have b := within_high hf i
    obtain ⟨q,j⟩ := out i k
    rw [ite_eq_right k,q] at a b
    rw [ite_eq_right j] at b
    simp only [add_zero] at b
    split_ifs at b with l
    · omega
    · exact ⟨by omega,l⟩
  refine ⟨?_,mem_brick.mpr fun i => ?_⟩
  · by_contra k
    exact (z _ k).2 rfl
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs with k
    · have a := within_low hf i
      have b := within_high hf i
      have a' := lo i
      have b' := hi i
      rw [ite_eq_left k] at a b a' b'
      unfold wide at a b ⊢
      push_cast
      have m0 : (0:ℤ) ≤ 2*(m:ℤ)+1 := by omega
      have l1 := mul_le_mul_of_nonneg_left a' m0
      have l2 := mul_le_mul_of_nonneg_left b' m0
      rw [mul_sub] at l1
      rw [mul_add _ (p' i)] at l2
      constructor
      · omega
      · split_ifs at b l2 <;> omega
    · rw [(z i k).1,sub_self]

/-- The factor for the change of the gauge. -/
def drift (m : ℕ) : ℝ :=
  Fintype.card Axis * (3 * (3 * (2 * (Fintype.card Axis * m) + (2*m+1))))

theorem drift_nonneg : 0 ≤ drift m := by
  unfold drift
  positivity

/-- The change from the gauge of one level to the gauge of the next level is nearly constant. -/
theorem comb_change {τ : Cell → Uni N} {g : (Axis → ℤ) → Uni N} {p' : Axis → ℤ} {ε : ℝ}
    (ε0 : 0 ≤ ε) (h : ∀ e : Cell, e.2 ∈ A → e.1 - wide m • p' ∈ brick A (8*m+4) →
      ‖((regauge g τ e : Uni N) : Matrix N N ℂ) - 1‖ ≤ ε) {b : Axis → ℤ} (hb : b ∈ brick A 3) :
    ‖((comb (knit A m τ) p' (p' + b) * (g (wide m • (p' + b)))⁻¹ : Uni N) : Matrix N N ℂ) -
      (comb (knit A m τ) p' p' * (g (wide m • p'))⁻¹ : Uni N)‖ ≤ drift m * ε := by
  let T := knit A m (regauge g τ)
  have small (e : Cell) (he : Within (p' - rad A 3) (p' + rad A 3) e) :
      ‖(T e : Matrix N N ℂ) - 1‖ ≤ 3 * ((2 * (Fintype.card Axis * m) + (2*m+1)) * ε) :=
    knit_small ε0 fun f hf => h f (reach_three he hf).1 (reach_three he hf).2
  obtain ⟨b1,b2⟩ := brick_rad hb
  have r0 : 0 ≤ rad A 3 := rad_nonneg (by norm_num)
  have e0 : 0 ≤ 3 * ((2 * (Fintype.card Axis * m) + (2*m+1)) * ε) := by positivity
  have w := way_small (x := T) (v := p') (b := b) (M := 3) (WilsonBend.brick_abs hb) e0 small
    (sub_le_self _ r0) (le_add_of_nonneg_right r0)
    (by rw [sub_eq_add_neg]; exact add_le_add_right b1 _) (add_le_add_right b2 _)
  have t : T = regauge (fun y => g (wide m • y)) (knit A m τ) := knit_regauge A m τ g
  rw [t,way_regauge] at w
  have e1 : comb (knit A m τ) p' (p' + b) = way (knit A m τ) p' b := by
    rw [comb,add_sub_cancel_left]
  have e2 : comb (knit A m τ) p' p' = 1 := by rw [comb,sub_self,way_zero]
  rw [e1,e2,one_mul]
  have q := WilsonBend.dist_mul_left (g (wide m • p')) (way (knit A m τ) p' b * (g (wide m • (p' + b)))⁻¹)
    (g (wide m • p'))⁻¹
  rw [mul_inv_cancel,← mul_assoc,Submonoid.coe_one] at q
  rw [← q]
  refine w.trans_eq ?_
  unfold drift
  push_cast
  ring

section
omit [Extra]
variable {θ ρ ρ' C c κ ε ζ n s : ℝ}

theorem first_number (θ0 : 0 ≤ θ) (ρ0' : 0 ≤ ρ') (hρ : ρ' ≤ ρ) (C0 : 0 ≤ C) (c0 : 0 ≤ c) (κ0 : 0 ≤ κ)
    (εζ : ε ≤ c * ζ) (ζ0 : 0 ≤ ζ) (n0 : 0 ≤ n) :
    θ * ρ' + C * (ε * (n + ρ')) + 4 * (κ * ε) * (θ * n) ≤
      θ * ρ + (C * c + C + 4 * κ * c * θ + 2 * κ * c * θ^2) * (ζ * (n + ρ)) := by
  have cz : 0 ≤ c * ζ := mul_nonneg c0 ζ0
  have ρ0 := ρ0'.trans hρ
  have a := mul_le_mul_of_nonneg_left hρ θ0
  have b : ε * (n + ρ') ≤ c * ζ * (n + ρ) :=
    mul_le_mul εζ (by linarith only [hρ]) (by linarith only [n0,ρ0']) cz
  have d : ε * n ≤ c * ζ * (n + ρ) := mul_le_mul εζ (by linarith only [ρ0]) n0 cz
  have b' := mul_le_mul_of_nonneg_left b C0
  have d' := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 4 * κ * θ)
  have w0 : 0 ≤ ζ * (n + ρ) := mul_nonneg ζ0 (add_nonneg n0 ρ0)
  have e : 0 ≤ (C + 2 * κ * c * θ^2) * (ζ * (n + ρ)) := by positivity
  linarith only [a,b',d',e]

theorem second_number (ρ0' : 0 ≤ ρ') (hρ : ρ' ≤ ρ) (C0 : 0 ≤ C) (c0 : 0 ≤ c) (κ0 : 0 ≤ κ)
    (θ0 : 0 ≤ θ) (εζ : ε ≤ c * ζ) (ζ0 : 0 ≤ ζ) (n0 : 0 ≤ n) (s0 : 0 ≤ s) :
    θ * s + C * (ε * s + ε * (n + ρ')^2 + (n + ρ') * ρ' + (n + ρ')^3) + 2 * (κ * ε) * (θ * n)^2 ≤
      θ * s + (C * c + C + 4 * κ * c * θ + 2 * κ * c * θ^2) *
        (ζ * s + ζ * (n + ρ)^2 + (n + ρ) * ρ + (n + ρ)^3) := by
  have cz : 0 ≤ c * ζ := mul_nonneg c0 ζ0
  have ρ0 := ρ0'.trans hρ
  have W0 : 0 ≤ n + ρ' := add_nonneg n0 ρ0'
  have W1 : n + ρ' ≤ n + ρ := by linarith only [hρ]
  have a : ε * s ≤ c * ζ * s := mul_le_mul_of_nonneg_right εζ s0
  have b : ε * (n + ρ')^2 ≤ c * ζ * (n + ρ)^2 :=
    mul_le_mul εζ (pow_le_pow_left₀ W0 W1 2) (sq_nonneg _) cz
  have d : (n + ρ') * ρ' ≤ (n + ρ) * ρ := mul_le_mul W1 hρ ρ0' (W0.trans W1)
  have e : (n + ρ')^3 ≤ (n + ρ)^3 := pow_le_pow_left₀ W0 W1 3
  have f : ε * n^2 ≤ c * ζ * (n + ρ)^2 :=
    mul_le_mul εζ (pow_le_pow_left₀ n0 (by linarith only [ρ0]) 2) (sq_nonneg _) cz
  have sum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add a b) d) e) C0
  have f' := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 2 * κ * θ^2)
  have w := W0.trans W1
  have x : 0 ≤ (C + 4 * κ * c * θ) * (ζ * s + ζ * (n + ρ)^2) := by positivity
  have y : 0 ≤ (C * c + 4 * κ * c * θ + 2 * κ * c * θ^2) * ((n + ρ) * ρ + (n + ρ)^3) := by positivity
  have z : 0 ≤ (2 * κ * c * θ^2) * (ζ * s) := by positivity
  linarith only [sum,f',x,y,z]

end

/-- **The recursion with the gauges.** -/
theorem advance (A : Finset Axis) (N : Type) [Fintype N] [DecidableEq N] (hm : 1 ≤ m) {B : ℝ}
    (B0 : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v w τ : Cell → Uni N} {K : Matrix N N ℂ} {r : Cell → ℝ}
      {p p' : Axis → ℤ} {n ρ s : ℝ}, p - wide m • p' ∈ brick A m → n ≤ B →
      Bump A p (regauge (comb τ p) u) (regauge (comb τ p) v) (regauge (comb τ p) w) K r n ρ s →
      ∃ K' r', Bump A p' (regauge (comb (knit A m τ) p') (step A m u τ))
        (regauge (comb (knit A m τ) p') (step A m v τ))
        (regauge (comb (knit A m τ) p') (step A m w τ)) K' r' (ratio A m * n)
        (ratio A m * ρ + C * (rough A (9*m+4) p τ u v w * (n + ρ)))
        (ratio A m * s + C * (rough A (9*m+4) p τ u v w * s + rough A (9*m+4) p τ u v w * (n + ρ)^2 +
          (n + ρ) * ρ + (n + ρ)^3)) := by
  let q : ℝ := (brick A 2).card * A.card
  let L : ℝ := 2 * √(Fintype.card N)
  let M : ℝ := q * (4 * √(Fintype.card N)) + 2 * B
  have q0 : 0 ≤ q := by positivity
  have L0 : 0 ≤ L := by positivity
  have M0 : 0 ≤ M := by positivity
  obtain ⟨C,C0,lev⟩ := level (m := m) A N hm (B := B + L + M) (by positivity)
  let c : ℝ := reach_bound (9*m+4)
  have c0 : 0 ≤ c := by unfold c reach_bound; positivity
  let κ : ℝ := drift m
  have κ0 : 0 ≤ κ := drift_nonneg
  have θ0 : 0 ≤ ratio A m := ratio_nonneg
  refine ⟨C * c + C + 4 * κ * c * ratio A m + 2 * κ * c * ratio A m^2,by positivity,?_⟩
  intro u v w τ K r p p' n ρ s hp hn h
  have n0 := h.n0
  have ρ0 := h.ρ0
  have s0 := h.s0
  set ζ := rough A (9*m+4) p τ u v w with hζ
  have ζ0 : 0 ≤ ζ := rough_nonneg
  let g := comb τ p
  let ε : ℝ := min (c * ζ) L
  have ε0 : 0 ≤ ε := le_min (by positivity) L0
  have εL : ε ≤ L := min_le_right _ _
  have εζ : ε ≤ c * ζ := min_le_left _ _
  let ρ' : ℝ := min ρ ((near A p).card * (4 * √(Fintype.card N)) + 2 * n)
  have hρ : ρ' ≤ ρ := min_le_left _ _
  have card : ((near A p).card : ℝ) ≤ q := by
    unfold q near
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul_right _ card_image_le
  have hρM : ρ' ≤ M := (min_le_right _ _).trans
    (add_le_add (mul_le_mul_of_nonneg_right card (by positivity)) (by linarith only [hn]))
  have h' := h.cap
  have ρ0' : 0 ≤ ρ' := h'.ρ0
  have region (e : Cell) (h1 : e.2 ∈ A) (h2 : e.1 - wide m • p' ∈ brick A (8*m+4)) :
      ‖((regauge g u e : Uni N) : Matrix N N ℂ) - 1‖ ≤ ε ∧
        ‖((regauge g v e : Uni N) : Matrix N N ℂ) - 1‖ ≤ ε ∧
        ‖((regauge g w e : Uni N) : Matrix N N ℂ) - 1‖ ≤ ε ∧
        ‖((regauge g τ e : Uni N) : Matrix N N ℂ) - 1‖ ≤ ε := by
    have two (x : Uni N) : ‖(x : Matrix N N ℂ) - 1‖ ≤ L := by
      have := norm_sub_le_two x 1
      rwa [Submonoid.coe_one] at this
    have hz : e.1 - p ∈ brick A (9*m+4) := by
      rw [mem_brick] at hp h2 ⊢
      intro i
      have a := hp i
      have b := h2 i
      rw [Pi.sub_apply] at a b ⊢
      split_ifs at a b ⊢ <;> push_cast at * <;> omega
    have k := close (p := p) (τ := τ) (u := u) (v := v) (w := w) hz h1
    rw [add_sub_cancel] at k
    exact ⟨le_min k.1 (two _),le_min k.2.1 (two _),le_min k.2.2.1 (two _),le_min k.2.2.2 (two _)⟩
  obtain ⟨r',b⟩ := lev hp h' ε0 (by linarith only [εL,B0,M0]) (by linarith only [hn,L0,M0])
    (by linarith only [hρM,L0,B0]) region
  have b' := b.regauge (k := fun y => comb (knit A m τ) p' y * (g (wide m • y))⁻¹) (ε := κ * ε)
    fun b hb => comb_change ε0 (fun e h1 h2 => (region e h1 h2).2.2.2) hb
  have back (x : Cell → Uni N) : regauge (fun y => comb (knit A m τ) p' y * (g (wide m • y))⁻¹)
      (step A m (regauge g x) (regauge g τ)) = regauge (comb (knit A m τ) p') (step A m x τ) := by
    rw [step_regauge,WilsonCharge.regauge_regauge]
    simp only [inv_mul_cancel_right]
  rw [back,back,back] at b'
  exact ⟨_,r',b'.mono le_rfl (first_number θ0 ρ0' hρ C0 c0 κ0 εζ ζ0 n0)
    (second_number ρ0' hρ C0 c0 κ0 θ0 εζ ζ0 n0 s0)⟩

end
end Theory.WilsonBump
