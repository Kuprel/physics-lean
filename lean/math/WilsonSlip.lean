import math.WilsonSlipCost

/-!
# The one-step bound

If the plaquettes of the lines of all levels below J are small (`Tame`), then a line of level J differs
from the line in the next slice in L^(2k) by at most a constant times k² √λ (`Limit.slip`). The
constant does not depend on the bounds for the plaquettes. The exponent k may be 4 times larger than
the exponents for the lower levels allow.
-/

set_option autoImplicit false

namespace Theory.WilsonSlip
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonNoise Theory.WilsonCocycle Theory.WilsonSmear Theory.WilsonFat Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius Theory.WilsonPairNoise
noncomputable section

/-! ## Numbers -/

/-- The blur is of a higher order. -/
theorem blur_number {κ J : ℕ} {k x B e : ℝ} (hκ : 4 ≤ κ) (hk : 1 ≤ k) (x0 : 0 ≤ x) (hB : 9 ≤ B)
    (h : k^κ * (x * B^J) ≤ e) : 3^J * (k^2*√x)^2 ≤ k^2*√x * √e := by
  have B0 : 0 ≤ B := by linarith only [hB]
  have a : 3^J * (k^2*√x) ≤ √e := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (3^J * (k^2*√x))^2 = k^4 * (√x)^2 * (3^J)^2 := by ring
      _ = k^4 * (x * 9^J) := by
        rw [Real.sq_sqrt x0,← pow_mul,mul_comm J 2,pow_mul]
        norm_num
        ring
      _ ≤ k^κ * (x * B^J) := by gcongr
      _ ≤ e := h
  calc 3^J * (k^2*√x)^2 = k^2*√x * (3^J * (k^2*√x)) := by ring
    _ ≤ k^2*√x * √e := mul_le_mul_of_nonneg_left a (by positivity)

/-- From the level J to a lower level the exponent may be doubled. -/
theorem fit_twice {κ i J : ℕ} {k x B ε : ℝ} (hk : 0 ≤ k) (x0 : 0 ≤ x) (hB : 256^κ ≤ B) (hi : i < J)
    (h : k^κ * (x * B^J) ≤ 4^κ * ε) : (2*k)^κ * (x * B^i) ≤ 4^κ * ε := by
  have B1 : 1 ≤ B := (one_le_pow₀ (by norm_num)).trans hB
  have B2 : 2^κ ≤ B := (pow_le_pow_left₀ (by norm_num) (by norm_num) κ).trans hB
  refine le_trans ?_ h
  calc (2*k)^κ * (x * B^i) = k^κ * (x * (2^κ * B^i)) := by rw [mul_pow]; ring
    _ ≤ k^κ * (x * (B * B^i)) := by gcongr
    _ = k^κ * (x * B^(i+1)) := by rw [pow_succ]; ring
    _ ≤ k^κ * (x * B^J) := by
      have : B^(i+1) ≤ B^J := pow_le_pow_right₀ B1 hi
      gcongr

/-! ## The bound -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [MeasurableSpace G]

/-- The plaquettes of the lines of level i are small in L^(2k) for all exponents which fit. -/
def Tame (R : Colour G N) (P : Measure (Cell → G)) (m κ : ℕ) (C₀ ε x : ℝ) (i : ℕ) : Prop :=
  ∀ (a : Axis) (k : ℕ), 1 ≤ k → (k:ℝ)^κ * (x * (2*m+1)^i) ≤ ε → ∀ v, ∀ c ∈ others a,
    ∀ c' ∈ others a, Small P (2*k) (fun y => bend (knits (others a) m i (field R y)) v c c')
      (C₀ * (k^3 * √(x * (2*m+1)^i)))

end

theorem others_card [Extra] (a : Axis) : 2 ≤ (others a).card := by
  rw [others,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
  omega

/-- The common number of lines near a site. -/
def mob [Extra] : ℝ := (5^(Extra.D+2) * (Extra.D+2) : ℕ)

theorem mob_pos [Extra] : 0 < mob := by unfold mob; positivity

/-- **The one-step bound** for one axis. -/
theorem slip_axis [Extra] (N : Type) [Fintype N] [DecidableEq N] {κ m : ℕ} (hκ : 8 ≤ κ)
    (hm : 256^κ ≤ 2*m+1) {D : ℝ} (hD : 0 ≤ D) {C₀ : ℝ} (hC : 0 ≤ C₀) (a : Axis) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
      [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {γ : Measure (Uni N)}
      [IsProbabilityMeasure γ] {P : Measure (Cell → G)} [IsProbabilityMeasure P] {x : ℝ}, 0 ≤ x →
      MeasurePreserving (fun g => g⁻¹) γ γ →
      (∀ j : ℕ, 1 ≤ j → Small γ (2*j) (fun g => (g : Matrix N N ℂ) - 1) (j*(D*√x))) →
      Steps R γ P a → ∀ {J : ℕ}, (∀ i < J, Tame R P m κ C₀ ε x i) → ∀ {c : Axis}, c ≠ a →
      ∀ {k : ℕ}, 1 ≤ k → (k:ℝ)^κ * (x * (2*m+1)^J) ≤ 4^κ * ε →
      Small P (2*k) (hitch R a c m J) (2*(21*mob*D + 1) * (k^2*√x)) := by
  have cr : (crowd (others a) : ℝ) = mob := by rw [crowd_others,mob]
  obtain ⟨ε₁,p1,noise⟩ := noise_size (κ := κ) (L := 4) (A := others a) (m := m) hκ (by norm_num)
    (by norm_num; exact hm) (others_card a) N hC hD
  let W : ℝ := 13 * ((Extra.D+3 : ℕ) * (m*(84*mob*D)))^2
  have W0 : 0 ≤ W := by positivity
  refine ⟨min ε₁ ((1/(1+W))^2/4^κ),lt_min p1 (by positivity),?_⟩
  intro ε e0 hε G _ _ _ _ _ _ _ _ R γ _ P _ x x0 hγ law step J tame c hc k hk fit
  have e1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have e2 : 4^κ * ε ≤ (1/(1+W))^2 := by
    have := hε.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity),mul_comm] at this
  have hB : (256:ℝ)^κ ≤ 2*m+1 := by exact_mod_cast hm
  have B9 : (9:ℝ) ≤ 2*m+1 := by
    have : (256:ℝ)^1 ≤ 256^κ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this,hB]
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have links : ∀ l ∈ box a c m J, l.2 ∈ others a ∧ ∀ c ∉ others a, l.1 c = 0 := fun l hl => by
    obtain ⟨h0,h1⟩ := box_links hc hl
    refine ⟨mem_others.mpr h1,fun c' h' => ?_⟩
    rw [mem_others,not_not] at h'
    rw [h',h0]
  have run (i : ℕ) (hi : i ≤ J) := noise e0 e1 (R := R) (P := P) links hγ x0 law i
    fun i' h' => tame i' (h'.trans_le hi) a
  have top : Small (stage γ (box a c m J) P) (2*k) (fun ω =>
      (follow (others a) m (dress ω.1 (field R ω.2)) (field R ω.2) J (0,c) : Matrix N N ℂ) -
        (knits (others a) m J (field R ω.2) (0,c) : Matrix N N ℂ)) (21*mob*(k^2*(D*√x))) := by
    have s := run J le_rfl k hk (by exact_mod_cast fit) univ (0,c) (mem_others.mpr hc)
    rw [cr] at s
    exact s.of_eq fun ω => by rw [stir,part_all]
  have lower : ∀ i < J, ∀ v, ∀ c' ∈ others a, Small (stage γ (box a c m J) P) (2*(2*k)) (fun ω =>
      (follow (others a) m (dress ω.1 (field R ω.2)) (field R ω.2) i (v,c') : Matrix N N ℂ) -
        (knits (others a) m i (field R ω.2) (v,c') : Matrix N N ℂ))
          (21*mob*((2*k : ℕ)^2*(D*√x))) := fun i hi v c' hc' => by
    have f := fit_twice (i := i) (by positivity) x0 hB hi fit
    have s := run i hi.le (2*k) (by omega) (by exact_mod_cast f) univ (v,c') hc'
    rw [cr] at s
    exact s.of_eq fun ω => by rw [stir,part_all]
  have all := cost_small (by omega : 1 ≤ 2*k) dress_state ((field_cont R).comp continuous_snd)
    (by have := mob_pos; positivity) lower top
  refine (slip_cost hc (by omega) step all).mono ?_
  have b := blur_number (by omega) k1 x0 B9 fit
  have r : √(4^κ * ε) ≤ 1/(1+W) := Real.sqrt_le_iff.mpr ⟨by positivity,e2⟩
  have w : W * √(4^κ * ε) ≤ 1 := by
    calc W * √(4^κ * ε) ≤ W * (1/(1+W)) := mul_le_mul_of_nonneg_left r W0
      _ ≤ 1 := by
        rw [mul_one_div,div_le_one (by positivity)]
        linarith only
  have z0 : 0 ≤ (k:ℝ)^2*√x := by positivity
  have b1 := mul_le_mul_of_nonneg_left b W0
  have b2 := mul_le_mul_of_nonneg_left w z0
  have e : 13 * 3^J * ((Extra.D+3 : ℕ) * (m*(21*mob*((2*k : ℕ)^2*(D*√x)))))^2 =
      W * (3^J * ((k:ℝ)^2*√x)^2) := by
    simp only [W]
    push_cast
    ring
  rw [e]
  linarith only [b1,b2]

/-- **The one-step bound.** The constant depends only on the size of the matrices and on the
dimension. -/
theorem _root_.Theory.WilsonVacuum.Limit.slip [Extra] (N : Type) [Fintype N] [DecidableEq N]
    [Nonempty N] : ∃ C : ℝ, 0 < C ∧ ∀ {κ m : ℕ}, 8 ≤ κ → 256^κ ≤ 2*m+1 → ∀ {C₀ : ℝ}, 0 ≤ C₀ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {G : Type} [Group G] [TopologicalSpace G]
        [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
        [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
        [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P → 0 < β → ∀ {J : ℕ},
        (∀ i < J, Tame R P m κ C₀ ε (1/β) i) → ∀ {a c : Axis}, c ≠ a → ∀ {k : ℕ}, 1 ≤ k →
        (k:ℝ)^κ * (1/β * (2*m+1)^J) ≤ 4^κ * ε →
        Small P (2*k) (hitch R a c m J) (C * (k^2*√(1/β))) := by
  obtain ⟨D,D0,one⟩ := Limit.one_step N
  refine ⟨2*(21*mob*D + 1),by have := mob_pos; positivity,?_⟩
  intro κ m hκ hm C₀ hC
  choose f f0 hf using fun a => slip_axis N hκ hm D0.le hC a
  obtain ⟨b,hb⟩ := Finite.exists_min f
  refine ⟨f b,f0 b,?_⟩
  intro ε e0 hε G _ _ _ _ _ _ _ _ R ν _ _ β P h hβ J tame a c hc k hk fit
  have := h.prob
  obtain ⟨γ,_,hγ,law,step⟩ := one hβ
  exact hf a e0 (hε.trans (hb a)) (by positivity) hγ (fun j hj => (law j hj).mono (by
    rw [mul_assoc,mul_left_comm])) (step h) tame hc hk fit

end
end Theory.WilsonSlip
