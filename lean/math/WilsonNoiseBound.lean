import math.WilsonNoiseSum

/-!
# The noise estimate

Independent noise of the size D√λ on the links changes a line of level J in L^(2k) by at most a
constant times k² √λ, if the plaquettes of the lines of all lower levels are small and if
k^κ λ B^J is small (`noise_size`). The constant does not depend on the bounds for the plaquettes.
-/

set_option autoImplicit false

namespace Theory.WilsonNoise
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonBump Theory.WilsonBend Theory.WilsonSmear Theory.WilsonFrobenius
open scoped Matrix Matrix.Norms.Frobenius Theory.WilsonPairNoise
noncomputable section

/-! ## Numbers -/

/-- The exponents may grow by the factor 64 from each level to the next lower one. At the top level
there is room for a factor L. -/
theorem fit_lower {κ n k i L : ℕ} {B x ε : ℝ} (hL : 1 ≤ L) (hB : (64*L)^κ ≤ B) (hn : 1 ≤ n)
    (x0 : 0 ≤ x) (h : (k:ℝ)^κ * (x * B^(i+n)) ≤ L^κ * ε) :
    ((32*k*2^n : ℕ) : ℝ)^κ * (x * B^i) ≤ ε := by
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have B0 : 0 ≤ B := (by positivity : (0:ℝ) ≤ (64*L)^κ).trans hB
  have a : (L*(32*2^n) : ℝ) ≤ (64*L)^n := by
    have e : (64*L:ℝ)^n = 32^n * 2^n * L^n := by rw [← mul_pow,← mul_pow]; norm_num
    rw [e]
    have p : (32:ℝ) ≤ 32^n := le_self_pow₀ (by norm_num) (by omega)
    have q : (L:ℝ) ≤ L^n := le_self_pow₀ L1 (by omega)
    calc (L*(32*2^n) : ℝ) = 32*2^n*L := by ring
      _ ≤ 32^n * 2^n * L^n := by gcongr
  have b : (L:ℝ)^κ * ((32*k*2^n : ℕ) : ℝ)^κ ≤ (k:ℝ)^κ * B^n := by
    push_cast
    calc (L:ℝ)^κ * (32*(k:ℝ)*2^n)^κ = (k:ℝ)^κ * (L*(32*2^n))^κ := by rw [← mul_pow,← mul_pow]; ring
      _ ≤ (k:ℝ)^κ * ((64*L)^n)^κ := by gcongr
      _ = (k:ℝ)^κ * ((64*L)^κ)^n := by rw [← pow_mul,← pow_mul,mul_comm n]
      _ ≤ (k:ℝ)^κ * B^n := by gcongr
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < L^κ)
  refine le_trans ?_ h
  calc (L:ℝ)^κ * (((32*k*2^n : ℕ) : ℝ)^κ * (x * B^i)) =
        (L:ℝ)^κ * ((32*k*2^n : ℕ) : ℝ)^κ * (x * B^i) := by ring
    _ ≤ (k:ℝ)^κ * B^n * (x * B^i) := mul_le_mul_of_nonneg_right b (mul_nonneg x0 (pow_nonneg B0 i))
    _ = (k:ℝ)^κ * (x * B^(i+n)) := by rw [pow_add]; ring

/-- The bound j³ √x is at most √ε / j. -/
theorem cube_small {κ j : ℕ} {x ε : ℝ} (hκ : 8 ≤ κ) (hj : 1 ≤ j) (x0 : 0 ≤ x)
    (h : (j:ℝ)^κ * x ≤ ε) : (j:ℝ)^3 * √x ≤ √ε / j := by
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have j0 : (0:ℝ) < j := zero_lt_one.trans_le j1
  have a : (j:ℝ)^8 * x ≤ ε := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ j1 hκ) x0).trans h
  rw [le_div_iff₀ j0]
  refine Real.le_sqrt_of_sq_le ?_
  calc ((j:ℝ)^3 * √x * j)^2 = (j:ℝ)^8 * (√x)^2 := by ring
    _ = (j:ℝ)^8 * x := by rw [Real.sq_sqrt x0]
    _ ≤ ε := a

theorem half_geom (J : ℕ) : ∑ i ∈ range J, (1/2 : ℝ)^i ≤ 2 := by
  have e : ∑ i ∈ range J, (1/2 : ℝ)^i = 2 - 2*(1/2)^J := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ,ih,pow_succ]
      ring
  rw [e]
  linarith only [(by positivity : (0:ℝ) ≤ (1/2)^J)]

/-- A factor 1/B at each level beats the growth √B. -/
theorem root_geom {θ B x : ℝ} (θ0 : 0 ≤ θ) (hB : 4 ≤ B) (hθ : θ ≤ 1/B) (x0 : 0 ≤ x) (i : ℕ) :
    θ^i * √(x * B^i) ≤ √x * (1/2)^i := by
  have B0 : 0 < B := by linarith only [hB]
  have a : θ^i * √(B^i) ≤ (1/2)^i := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow,Real.sq_sqrt (pow_nonneg B0.le i),← pow_mul,mul_comm i 2,pow_mul,← mul_pow,← pow_mul,
      mul_comm i 2,pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ i
    have s : θ^2 ≤ (1/B)^2 := pow_le_pow_left₀ θ0 hθ 2
    calc θ^2*B ≤ (1/B)^2*B := mul_le_mul_of_nonneg_right s B0.le
      _ = 1/B := by field_simp
      _ ≤ 1/4 := by
        rw [div_le_div_iff₀ B0 (by norm_num)]
        linarith only [hB]
      _ = (1/2)^2 := by norm_num
  rw [Real.sqrt_mul x0]
  calc θ^i * (√x * √(B^i)) = √x * (θ^i * √(B^i)) := by ring
    _ ≤ √x * (1/2)^i := mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg x)

/-! ## The distances from a flat field -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {E : Finset Cell} {A : Finset Axis} {m : ℕ}
  {γ : Measure (Uni N)} [IsProbabilityMeasure γ] {P : Measure (Cell → G)} [IsProbabilityMeasure P]

/-- The number of sites near the changed link. -/
def patch (A : Finset Axis) (m : ℕ) : ℕ := (brick A (9*m+4)).card

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G] in
theorem strain_small (hγ : MeasurePreserving (fun g => g⁻¹) γ γ) {q i : ℕ} (hq : 1 ≤ q) {b δ : ℝ}
    (hb : ∀ v, ∀ c ∈ A, ∀ c' ∈ A, Small P q (fun x => bend (knits A m i (field R x)) v c c') b)
    (hs : ∀ (S : Finset E) (e : Cell), e.2 ∈ A → Small (stage γ E P) q (stir R A m i e S) δ)
    (S : Finset E) (l : E) : Small (stage γ E P) q (strain R A m S l i)
      (patch A m * (A.card * (A.card * b) + A.card * (3*δ))) := by
  have a (z : Axis → ℤ) (c : Axis) (hc : c ∈ A) (c' : Axis) (hc' : c' ∈ A) :
      Small (stage γ E P) q (fun ω => bend (knits A m i (field R ω.2)) (home m i l.1.1 + z) c c') b :=
    (hb _ c hc c' hc').comp state_law
  have d (z : Axis → ℤ) (c : Axis) (hc : c ∈ A) : Small (stage γ E P) q (fun ω =>
      ‖stir R A m i (home m i l.1.1 + z,c) S ω‖ + ‖stir R A m i (home m i l.1.1 + z,c) (insert l S) ω‖ +
        ‖stir R A m i (home m i l.1.1 + z,c) (insert l S) (mirror l ω)‖) (3*δ) :=
    (((hs S _ hc).norm.add hq (hs _ _ hc).norm).add hq ((hs _ _ hc).comp (mirror_law hγ l)).norm).mono
      (by ring_nf; exact le_rfl)
  have t := Small.sum (μ := stage γ E P) hq (s := brick A (9*m+4))
    (A := fun _ => A.card * (A.card * b) + A.card * (3*δ)) fun z _ =>
      ((Small.sum hq (s := A) (A := fun _ => A.card * b) fun c hc =>
        (Small.sum hq (s := A) (A := fun _ => b) fun c' hc' => a z c hc c' hc').mono (by simp)).mono
          (by simp)).add hq ((Small.sum hq (s := A) (A := fun _ => 3*δ) fun c hc => d z c hc).mono
            (B := A.card * (3*δ)) (by simp))
  exact (t.mono (by rw [sum_const,nsmul_eq_mul]; exact le_rfl)).of_eq fun _ => rfl

/-- The factor for the sizes of the distances. -/
def weight (A : Finset Axis) (m : ℕ) (C₀ D : ℝ) : ℝ :=
  patch A m * (A.card * (A.card * C₀) + A.card * (3*(21*crowd A*D)))

theorem weight_nonneg {C₀ D : ℝ} (h : 0 ≤ C₀) (k : 0 ≤ D) : 0 ≤ weight A m C₀ D := by
  unfold weight
  positivity

/-- **The noise estimate.** At the level J the exponent may exceed the bound for the lower levels by
the factor L. -/
theorem noise_size {κ L : ℕ} (hκ : 8 ≤ κ) (hL : 1 ≤ L) (hm : (64*L)^κ ≤ 2*m+1) (h2 : 2 ≤ A.card)
    (N : Type) [Fintype N] [DecidableEq N] {C₀ D : ℝ} (hC : 0 ≤ C₀) (hD : 0 ≤ D) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {R : Colour G N}
        {E : Finset Cell} {γ : Measure (Uni N)} [IsProbabilityMeasure γ] {P : Measure (Cell → G)}
        [IsProbabilityMeasure P] {x : ℝ}, (∀ l ∈ E, l.2 ∈ A ∧ ∀ c ∉ A, l.1 c = 0) →
        MeasurePreserving (fun g => g⁻¹) γ γ → 0 ≤ x →
        (∀ j : ℕ, 1 ≤ j → Small γ (2*j) (fun g => (g : Matrix N N ℂ) - 1) (j*(D*√x))) →
        ∀ J : ℕ, (∀ i < J, ∀ k : ℕ, 1 ≤ k → (k:ℝ)^κ * (x * (2*m+1)^i) ≤ ε → ∀ v, ∀ c ∈ A, ∀ c' ∈ A,
          Small P (2*k) (fun y => bend (knits A m i (field R y)) v c c')
            (C₀ * (k^3 * √(x * (2*m+1)^i)))) →
        ∀ k : ℕ, 1 ≤ k → (k:ℝ)^κ * (x * (2*m+1)^J) ≤ L^κ * ε → ∀ (S : Finset E) (e : Cell),
          e.2 ∈ A → Small (stage γ E P) (2*k) (stir R A m J e S) (21*crowd A*(k^2*(D*√x))) := by
  have hm64 : 64^κ ≤ 2*m+1 := (Nat.pow_le_pow_left (by omega) κ).trans hm
  have m1 : 1 ≤ m := by
    have : 2 ≤ 64^κ := (by norm_num : 2 ≤ 64^1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  obtain ⟨c,C,c0,C0,eff⟩ := effect (N := N) m1 h2
  let K : ℝ := weight A m C₀ D
  have K0 : 0 ≤ K := weight_nonneg hC hD
  let M₀ : ℝ := 1 + 2*(c*K) + 32*D + 2048*(D*(C*(4*D + 128*K)))
  have M₀1 : 1 ≤ M₀ := by
    have : 0 ≤ 2*(c*K) + 32*D + 2048*(D*(C*(4*D + 128*K))) := by positivity
    simp only [M₀]
    linarith only [this]
  have M₀0 : 0 < M₀ := zero_lt_one.trans_le M₀1
  have L1 : (1:ℝ) ≤ (L:ℝ)^κ := one_le_pow₀ (by exact_mod_cast hL)
  have L0 : (0:ℝ) < (L:ℝ)^κ := zero_lt_one.trans_le L1
  refine ⟨(1/M₀)^2/L^κ,by positivity,fun {ε} e0 hε => ?_⟩
  rw [le_div_iff₀ L0,mul_comm] at hε
  obtain ⟨M,hM,eM⟩ : ∃ M, M₀ ≤ M ∧ (L:ℝ)^κ * ε = (1/M)^2 := by
    have p : 0 < (L:ℝ)^κ * ε := mul_pos L0 e0
    have q : √((L:ℝ)^κ * ε) ≤ 1/M₀ := Real.sqrt_le_iff.mpr ⟨by positivity,hε⟩
    refine ⟨1/√((L:ℝ)^κ * ε),?_,?_⟩
    · rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
      calc M₀ * √((L:ℝ)^κ * ε) ≤ M₀ * (1/M₀) := mul_le_mul_of_nonneg_left q M₀0.le
        _ = 1 := by field_simp
    · rw [one_div_one_div,Real.sq_sqrt p.le]
  have M1 : 1 ≤ M := M₀1.trans hM
  have M0 : 0 < M := zero_lt_one.trans_le M1
  have εL : ε ≤ (L:ℝ)^κ * ε := le_mul_of_one_le_left e0.le L1
  have εM : ε ≤ (1/M)^2 := εL.trans_eq eM
  have root : √((1/M)^2) = 1/M := Real.sqrt_sq (by positivity)
  intro G _ _ _ _ _ _ _ _ R E γ _ P _ x hE hγ x0 ha J
  set B : ℝ := 2*m+1 with hBd
  have hB : (64:ℝ)^κ ≤ B := by rw [hBd]; exact_mod_cast hm64
  have hBL : (64*L:ℝ)^κ ≤ B := by rw [hBd]; exact_mod_cast hm
  have B4 : 4 ≤ B := by
    have : (64:ℝ)^1 ≤ 64^κ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this,hB]
  have B1 : 1 ≤ B := by linarith only [B4]
  have B0 : 0 ≤ B := by linarith only [B4]
  have s0 : 0 ≤ √x := Real.sqrt_nonneg x
  have grows (i : ℕ) : √x ≤ √(x*B^i) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right x0 (one_le_pow₀ B1))
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    intro hb k hk fit S e he
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have low (i : ℕ) (hi : i < J) (j : ℕ) (hj : 1 ≤ j) (f : (j:ℝ)^κ * (x * B^i) ≤ ε)
        (S : Finset E) (l : E) : Small (stage γ E P) (2*j) (strain R A m S l i)
          (K * (j^3 * √(x*B^i))) := by
      have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
      refine (strain_small hγ (by omega : 1 ≤ 2*j) (hb i hi j hj f) (ih i hi
        (fun i' h' => hb i' (h'.trans hi)) j hj (f.trans εL)) S l).mono ?_
      have y : (j:ℝ)^2 * √x ≤ j^3 * √(x*B^i) :=
        mul_le_mul (pow_le_pow_right₀ j1 (by norm_num)) (grows i) s0 (by positivity)
      have y' := mul_le_mul_of_nonneg_left y
        (by positivity : 0 ≤ (patch A m : ℝ) * (A.card * (3*(21*crowd A*D))))
      have e : K * ((j:ℝ)^3 * √(x*B^i)) = patch A m * (A.card * (A.card * (C₀ * (j^3 * √(x*B^i))))) +
          patch A m * (A.card * (3*(21*crowd A*D))) * (j^3 * √(x*B^i)) := by
        simp only [K,weight]
        ring
      rw [e]
      linarith only [y']
    let r (i : ℕ) : ℕ := 32*k*2^(J-i)
    have r1 (i : ℕ) : 2^(J-i) ≤ r i := Nat.le_mul_of_pos_left _ (by omega)
    have r2 (i : ℕ) : 1 ≤ r i := (Nat.one_le_two_pow).trans (r1 i)
    have fr (i : ℕ) (hi : i < J) : ((r i : ℕ) : ℝ)^κ * (x * B^i) ≤ ε :=
      fit_lower hL hBL (by omega) x0 (by rwa [Nat.add_sub_cancel' hi.le])
    have f4 (i : ℕ) (hi : i < J) : ((4*k : ℕ) : ℝ)^κ * (x * B^i) ≤ ε := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ κ)
        (mul_nonneg x0 (pow_nonneg B0 i))).trans (fr i hi)
      have : 1 ≤ 2^(J-i) := Nat.one_le_two_pow
      exact_mod_cast (by nlinarith only [this,hk] : 4*k ≤ 32*k*2^(J-i))
    have hW (S : Finset E) (l : E) (_ : l ∉ S) (i : ℕ) (hi : i < J) :
        Small (stage γ E P) (2^(J-i)*(64*k)) (strain R A m S l i) (K * ((r i)^3 * √(x*B^i))) := by
      have a := low i hi (r i) (r2 i) (fr i hi) S l
      rwa [show 2*r i = 2^(J-i)*(64*k) by simp only [r]; ring] at a
    have hV (S : Finset E) (l : E) (_ : l ∉ S) (i : ℕ) (hi : i < J) :
        Small (stage γ E P) (8*k) (strain R A m S l i) (K * (((4*k : ℕ) : ℝ)^3 * √(x*B^i))) := by
      have a := low i hi (4*k) (by omega) (f4 i hi) S l
      rwa [show 2*(4*k) = 8*k by ring] at a
    have cK : c * (K/M) ≤ 1/2 := by
      rw [← mul_div_assoc,div_le_iff₀ M0]
      have : 0 ≤ 1 + 32*D + 2048*(D*(C*(4*D + 128*K))) := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (by norm_num))
      simp only [M₀]
      linarith only [this]
    have hP : ∏ i ∈ range J, (1 + c*(K * ((r i)^3 * √(x*B^i)))) ≤ 2 := by
      refine prod_two (W := fun i => K * (((r i : ℕ) : ℝ)^3 * √(x*B^i))) (δ := K/M) c0
        (fun i _ => mul_nonneg K0 (by positivity)) (fun i hi => ?_) (div_nonneg K0 M0.le) cK
      have a := cube_small hκ (r2 i) (mul_nonneg x0 (pow_nonneg B0 i)) ((fr i hi).trans εM)
      rw [root] at a
      have b : (1/M)/(r i) ≤ (1/M) * (1/2)^(J-i) := by
        have p : (2:ℝ)^(J-i) ≤ (r i : ℕ) := by exact_mod_cast r1 i
        have q : ((r i : ℕ) : ℝ)⁻¹ ≤ ((2:ℝ)^(J-i))⁻¹ := inv_anti₀ (by positivity) p
        have h : (1/2 : ℝ)^(J-i) = ((2:ℝ)^(J-i))⁻¹ := by rw [one_div,inv_pow]
        rw [div_eq_mul_inv,h]
        exact mul_le_mul_of_nonneg_left q (by positivity)
      calc K * ((r i)^3 * √(x*B^i)) ≤ K * ((1/M) * (1/2)^(J-i)) :=
            mul_le_mul_of_nonneg_left (a.trans b) K0
        _ = K/M * (1/2)^(J-i) := by ring
    have hv : ∑ i ∈ range J, ratio A m^i * (K * (((4*k : ℕ) : ℝ)^3 * √(x*B^i))) ≤
        128*(K*(k^3*√x)) := by
      have a (i : ℕ) : ratio A m^i * (K * (((4*k : ℕ) : ℝ)^3 * √(x*B^i))) ≤
          64*(K*(k^3*√x)) * (1/2)^i := by
        have g := mul_le_mul_of_nonneg_left (root_geom (θ := ratio A m) ratio_nonneg B4 (ratio_le h2) x0 i)
          (by positivity : 0 ≤ 64*(K*(k:ℝ)^3))
        push_cast
        linarith only [g]
      refine (sum_le_sum fun i _ => a i).trans ?_
      rw [← mul_sum]
      have := mul_le_mul_of_nonneg_left (half_geom J) (by positivity : 0 ≤ 64*(K*((k:ℝ)^3*√x)))
      linarith only [this]
    have top : (k:ℝ)^3 * √(x*B^J) ≤ 1/M := by
      have a := cube_small hκ hk (mul_nonneg x0 (pow_nonneg B0 J)) (fit.trans_eq eM)
      rw [root] at a
      exact a.trans (div_le_self (by positivity) k1)
    have ks : (k:ℝ) * √x ≤ 1/M :=
      (mul_le_mul (le_self_pow₀ k1 (by norm_num)) (grows J) s0 (by positivity)).trans top
    have hσ : 32*k*(D*√x) ≤ 1 := by
      have a := mul_le_mul_of_nonneg_left ks (by positivity : 0 ≤ 32*D)
      have b : 32*D*(1/M) ≤ 1 := by
        rw [mul_one_div,div_le_one M0]
        have : 0 ≤ 1 + 2*(c*K) + 2048*(D*(C*(4*D + 128*K))) := by positivity
        refine le_trans ?_ hM
        simp only [M₀]
        linarith only [this]
      linarith only [a,b]
    have small : 2048 * (B^J * (D*√x) * (C * (4*(k*(D*√x)) + 128*(K*(k^3*√x))))) ≤ 1 := by
      have a : (k:ℝ)^3 * (x*B^J) ≤ (1/M)^2 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ k1 (by omega))
          (mul_nonneg x0 (pow_nonneg B0 J))).trans (fit.trans_eq eM)
      have b : (k:ℝ) ≤ k^3 := le_self_pow₀ k1 (by norm_num)
      have q0 : 0 ≤ 2048*(D*(C*(4*D + 128*K))) := by positivity
      have d := mul_le_mul_of_nonneg_left a q0
      have e : 2048*(D*(C*(4*D + 128*K)))*(1/M)^2 ≤ 1 := by
        have f : 2048*(D*(C*(4*D + 128*K))) ≤ M := by
          have : 0 ≤ 1 + 2*(c*K) + 32*D := by positivity
          refine le_trans ?_ hM
          simp only [M₀]
          linarith only [this]
        calc _ ≤ M * (1/M)^2 := mul_le_mul_of_nonneg_right f (by positivity)
          _ = 1/M := by field_simp
          _ ≤ 1 := (div_le_one M0).mpr M1
      have g : (k:ℝ) * (x*B^J) ≤ k^3 * (x*B^J) :=
        mul_le_mul_of_nonneg_right b (mul_nonneg x0 (pow_nonneg B0 J))
      have g' := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 2048*(D*(C*(4*D))))
      have sq : √x * √x = x := Real.mul_self_sqrt x0
      have h : 2048 * (B^J * (D*√x) * (C * (4*(k*(D*√x)) + 128*(K*(k^3*√x))))) =
          2048*(D*(C*(4*D))) * (k * (√x*√x*B^J)) + 2048*(D*(C*(128*K))) * (k^3 * (√x*√x*B^J)) := by
        ring
      rw [h,sq]
      linarith only [g',d,e]
    exact walk_size c0 C0 eff h2 hE hγ (mul_nonneg hD s0) ha hk he hW hV hP (by positivity) hv hσ
      small S

end

end
end Theory.WilsonNoise
