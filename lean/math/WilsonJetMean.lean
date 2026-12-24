import math.WilsonJetLevel
import math.WilsonBumpJet
/-!
# Averages of jets, jets of links and of paths, in the normalised norms

The unitary average of finitely many jets is a jet, and its linear part is the mean of the linear parts (`Jet.cay`,
`Jet.mid`). The proof expands the Cayley transform with the resolvents of the skew parts (`cay_first`, `cay_second`).
A triple of unitary matrices (u,v,w) which are close to 1, such that v - u and w - u are nearly r K and -r K and
v + w - 2u is nearly (r K)², is a jet whose linear part consists of these differences (`Jet.edge`). Three equal matrices
form a jet with the linear part 0 (`Jet.same`). The jets form a group (`jets`), and so do the jets with the linear
part 0 (`still`).
-/

set_option autoImplicit false

namespace Theory.WilsonJet
open Finset Theory.WilsonCayley Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonUnder
open Theory.WilsonTriple (res cay_res part_res res_sub part_diff mean_smul uni_change)
open scoped Matrix BigOperators
noncomputable section

variable {D : Type*} {N : D → Type} [∀ d, Fintype (N d)] [∀ d, DecidableEq (N d)] [∀ d, Nonempty (N d)] {A : Scale D N}

/-! ## Bounds for the errors -/

theorem twin_comm (o o' : D → ℕ → ℝ) (d : D) (n : ℕ) : twin o o' d n = twin o' o d n := mul_comm _ _

/-- The size of a second difference. -/
def Scale.e0 (A : Scale D N) (d : D) (n : ℕ) : ℝ := A.w d (n+1)^2 + A.s d n

omit [∀ d, Nonempty (N d)] in
theorem Scale.ww_le (A : Scale D N) (d : D) (n : ℕ) : twin A.w A.w d n ≤ A.e0 d n := by
  have a := A.s0 d n
  unfold twin Scale.e0
  linarith only [a,pow_two (A.w d (n+1))]

omit [∀ d, Nonempty (N d)] in
theorem Scale.s_le (A : Scale D N) (d : D) (n : ℕ) : A.s d n ≤ A.e0 d n := le_add_of_nonneg_left (sq_nonneg _)

omit [∀ d, Nonempty (N d)] in
theorem Scale.εw_le (A : Scale D N) (d : D) (n : ℕ) : A.ε d (n+1) * A.w d (n+2)^2 ≤ A.ε d (n+2) * A.w d (n+2)^2 :=
  mul_le_mul_of_nonneg_right (A.εm d (n+1).le_succ) (sq_nonneg _)

omit [∀ d, Nonempty (N d)] in
theorem Scale.ε0_le (A : Scale D N) (d : D) (n : ℕ) : twin A.ε A.e0 d n ≤ A.e2 d n := by
  have a := A.εw_le d n
  have b := mul_nonneg (A.w0 d (n+1)) (A.ρ0 d (n+1))
  unfold twin Scale.e0 Scale.e2
  linarith only [a,b,mul_add (A.ε d (n+1)) (A.w d (n+1+1)^2) (A.s d (n+1))]

omit [∀ d, Nonempty (N d)] in
theorem Scale.εww_le (A : Scale D N) (d : D) (n : ℕ) : twin A.ε (twin A.w A.w) d n ≤ A.e2 d n :=
  (mul_le_mul_of_nonneg_left (A.ww_le d (n+1)) (A.ε0 d _)).trans (A.ε0_le d n)

omit [∀ d, Nonempty (N d)] in
theorem Scale.wwε_le (A : Scale D N) (d : D) (n : ℕ) : twin A.w (twin A.ε A.w) d n ≤ A.e2 d n := by
  have a := mul_nonneg (A.ε0 d (n+1)) (A.s0 d (n+1))
  have b := mul_nonneg (A.w0 d (n+1)) (A.ρ0 d (n+1))
  have c := mul_le_mul_of_nonneg_right (A.wm d (n+1).le_succ) (mul_nonneg (A.ε0 d (n+2)) (A.w0 d (n+2)))
  have e : A.w d (n+2) * (A.ε d (n+2) * A.w d (n+2)) = A.ε d (n+2) * A.w d (n+2)^2 := by ring
  exact c.trans (e.trans_le (by unfold Scale.e2; linarith only [a,b]))

omit [∀ d, Nonempty (N d)] in
theorem Scale.wρ_le (A : Scale D N) (d : D) (n : ℕ) : twin A.w A.ρ d n ≤ A.e2 d n := by
  have a := mul_nonneg (A.ε0 d (n+1)) (A.s0 d (n+1))
  have b := mul_nonneg (A.ε0 d (n+2)) (sq_nonneg (A.w d (n+2)))
  unfold twin Scale.e2
  linarith only [a,b]

/-! ## Resolvents -/

section
variable {M M' M₁ M₂ f P Q S T : ∀ d, Matrix (N d) (N d) ℂ} {g : D → ℕ → ℝ}

theorem res_under (h : Under f g) : Under (fun d => res (M d) * f d) g := h.top_mul fun d => top_res (M d)

theorem under_res (h : Under f g) : Under (fun d => f d * res (M d)) g := h.mul_top fun d => top_res (M d)

/-- The skew part. -/
theorem under_part (h : Under f g) : Under (fun d => part (f d)) g := (h.sub h.star).smul (1/4)

/-- The difference of two skew parts. -/
theorem under_diff (h : Under (fun d => M d - M' d) g) : Under (fun d => part (M d) - part (M' d)) g :=
  (under_part h).congr fun d => by rw [part_diff]; rfl

/-- The second difference of the skew parts. -/
theorem under_diffs (h : Under (fun d => M₁ d + M₂ d - (2:ℝ) • M d) g) :
    Under (fun d => (part (M₁ d) - part (M d)) + (part (M₂ d) - part (M d))) g :=
  (under_part h).congr fun d => by
    simp only [part,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial]
    module

/-- Products with resolvents of small skew matrices. -/
theorem sandwich (h : Under f g) (a : Under (fun d => res (M d) - 1) A.ε) (b : Under (fun d => res (M' d) - 1) A.ε) :
    Under (fun d => res (M d) * f d * res (M' d) - f d) (twin A.ε g) :=
  ((under_res (M := M') (a.mul h)).add ((h.mul b).mono fun d n => (twin_comm _ _ d n).le)).congr fun d => by
    noncomm_ring

theorem near_cay (h : Under (fun d => M d - 1) g) : Under (fun d => (cay (M d) : Matrix (N d) (N d) ℂ) - 1) g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d n => (level_cay_sub_one n _).trans (h d n)⟩

theorem lip_cay (h : Under (fun d => M d - M' d) g) :
    Under (fun d => (cay (M d) : Matrix (N d) (N d) ℂ) - (cay (M' d) : Matrix (N d) (N d) ℂ)) g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d n => (level_cay_lip n _ _).trans (h d n)⟩

theorem near_res (h : Under (fun d => M d - 1) g) : Under (fun d => res (M d) - 1) g :=
  (under_res (M := M) (under_part h)).congr fun d => by rw [part_sub_one,part_res]

/-- The first difference of the skew parts. -/
theorem half_diff (a : Under (fun d => M d - M' d - P d) g) (b : Under (fun d => P d + (P d)ᴴ) g) :
    Under (fun d => part (M d) - part (M' d) - (1/2 : ℝ) • P d) g :=
  (((a.smul (1/4)).sub (a.star.smul (1/4))).sub (b.smul (1/4))).congr fun d => by
    rw [part_diff]
    simp only [Matrix.conjTranspose_sub]
    module

/-- The second difference of the skew parts. The selfadjoint part Q disappears. -/
theorem half_second (sq : ∀ d, (Q d)ᴴ = Q d) (a : Under (fun d => M₁ d + M₂ d - (2:ℝ) • M d - Q d - S d) g)
    (b : Under (fun d => S d + (S d)ᴴ) g) :
    Under (fun d => (part (M₁ d) - part (M d)) + (part (M₂ d) - part (M d)) - (1/2 : ℝ) • S d) g :=
  (((a.smul (1/4)).sub (a.star.smul (1/4))).sub (b.smul (1/4))).congr fun d => by
    rw [part_diff,part_diff]
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,sq d,star_trivial]
    module

/-- The first difference of the averages. -/
theorem cay_first (a : Under (fun d => res (M d) - 1) A.ε) (b : Under (fun d => res (M' d) - 1) A.ε)
    (h : Under (fun d => part (M d) - part (M' d) - (1/2 : ℝ) • P d) A.e1)
    (w : Under (fun d => part (M d) - part (M' d)) A.w) :
    Under (fun d => (cay (M d) : Matrix (N d) (N d) ℂ) - (cay (M' d) : Matrix (N d) (N d) ℂ) - P d) A.e1 :=
  (((show Under _ A.e1 from sandwich w a b).smul 2).add (h.smul 2)).congr fun d => by
    have e := res_sub (M d) (M' d)
    rw [cay_res,cay_res,← e]
    module

/-- One of the two quadratic terms of the second difference. -/
theorem cay_square (a : Under (fun d => res (M d) - 1) A.ε) (b : Under (fun d => res (M' d) - 1) A.ε)
    (w : Under (fun d => part (M d) - part (M' d)) A.w) (t : Under T A.w)
    (h : Under (fun d => part (M d) - part (M' d) - T d) fun d n => A.ρ d n + A.e1 d n) :
    Under (fun d => res (M d) * ((part (M d) - part (M' d)) * res (M' d) * (part (M d) - part (M' d))) * res (M' d) -
      T d * T d) A.e2 := by
  have h1 := (sandwich ((under_res (M := M') w).mul w) a b).mono A.εww_le
  have h2 := (w.mul (b.mul w)).mono A.wwε_le
  have c (d : D) (n : ℕ) : twin A.w (fun d n => A.ρ d n + A.e1 d n) d n ≤ 2 * A.e2 d n := by
    have x := A.wρ_le d n
    have y := A.wwε_le d n
    unfold twin Scale.e1 at *
    linarith only [x,y,mul_add (A.w d (n+1)) (A.ρ d (n+1)) (A.ε d (n+1+1) * A.w d (n+1+1))]
  have h3 := ((h.mul w).mono fun d n => (twin_comm _ _ d n).le).trans ⟨2,zero_le_two,c⟩
  have h4 := (t.mul h).trans ⟨2,zero_le_two,c⟩
  exact (((h1.add h2).add h3).add h4).congr fun d => by noncomm_ring

/-- The second difference of the averages, expressed with the differences of the skew parts. -/
theorem cay_expand {N : Type} [Fintype N] [DecidableEq N] (M M₁ M₂ : Matrix N N ℂ) :
    (cay M₁ : Matrix N N ℂ) + (cay M₂ : Matrix N N ℂ) - (2:ℝ) • (cay M : Matrix N N ℂ) =
      (2:ℝ) • (res M * ((part M₁ - part M) + (part M₂ - part M)) * res M) +
        (2:ℝ) • (res M₁ * ((part M₁ - part M) * res M * (part M₁ - part M)) * res M) +
          (2:ℝ) • (res M₂ * ((part M₂ - part M) * res M * (part M₂ - part M)) * res M) := by
  have g (M' : Matrix N N ℂ) : res M' - res M = res M * (part M' - part M) * res M +
      res M' * ((part M' - part M) * res M * (part M' - part M)) * res M := by
    have e := res_sub M' M
    have f : res M' = res M + (res M' - res M) := by abel
    calc _ = res M' * (part M' - part M) * res M := e
      _ = (res M + (res M' - res M)) * (part M' - part M) * res M := by rw [← f]
      _ = _ := by
        rw [e]
        noncomm_ring
  have c : (cay M₁ : Matrix N N ℂ) + (cay M₂ : Matrix N N ℂ) - (2:ℝ) • (cay M : Matrix N N ℂ) =
      (2:ℝ) • (res M₁ - res M) + (2:ℝ) • (res M₂ - res M) := by
    rw [cay_res,cay_res,cay_res]
    module
  rw [c,g M₁,g M₂]
  simp only [Matrix.mul_add,Matrix.add_mul]
  module

/-- The size of the second difference of the averages. -/
theorem cay_size (w₁ : Under (fun d => part (M₁ d) - part (M d)) A.w)
    (w₂ : Under (fun d => part (M₂ d) - part (M d)) A.w)
    (Y : Under (fun d => (part (M₁ d) - part (M d)) + (part (M₂ d) - part (M d))) A.e0) :
    Under (fun d => (cay (M₁ d) : Matrix (N d) (N d) ℂ) + (cay (M₂ d) : Matrix (N d) (N d) ℂ) -
      (2:ℝ) • (cay (M d) : Matrix (N d) (N d) ℂ)) A.e0 := by
  have q {M' : ∀ d, Matrix (N d) (N d) ℂ} (w : Under (fun d => part (M' d) - part (M d)) A.w) :=
    under_res (M := M) (res_under (M := M') (((under_res (M := M) w).mul w).mono A.ww_le))
  exact ((((under_res (M := M) (res_under (M := M) Y)).smul 2).add ((q w₁).smul 2)).add ((q w₂).smul 2)).congr
    fun d => cay_expand _ _ _

/-- The second difference of the averages. -/
theorem cay_second (a : Under (fun d => res (M d) - 1) A.ε)
    (a₁ : Under (fun d => res (M₁ d) - 1) A.ε) (a₂ : Under (fun d => res (M₂ d) - 1) A.ε)
    (w₁ : Under (fun d => part (M₁ d) - part (M d)) A.w)
    (w₂ : Under (fun d => part (M₂ d) - part (M d)) A.w) (t : Under T A.w)
    (Y : Under (fun d => (part (M₁ d) - part (M d)) + (part (M₂ d) - part (M d))) A.e0)
    (h₁ : Under (fun d => part (M₁ d) - part (M d) - (1/2 : ℝ) • T d) fun d n => A.ρ d n + A.e1 d n)
    (h₂ : Under (fun d => part (M₂ d) - part (M d) + (1/2 : ℝ) • T d) fun d n => A.ρ d n + A.e1 d n)
    (y : Under (fun d => (part (M₁ d) - part (M d)) + (part (M₂ d) - part (M d)) - (1/2 : ℝ) • S d) A.e2) :
    Under (fun d => (cay (M₁ d) : Matrix (N d) (N d) ℂ) + (cay (M₂ d) : Matrix (N d) (N d) ℂ) -
      (2:ℝ) • (cay (M d) : Matrix (N d) (N d) ℂ) - T d * T d - S d) A.e2 := by
  have s1 := (sandwich Y a a).mono A.ε0_le
  have q1 := cay_square a₁ a w₁ (t.smul (1/2)) h₁
  have q2 := cay_square a₂ a w₂ (t.smul (-(1/2))) (h₂.congr fun d => by module)
  refine ((((s1.smul 2).add (y.smul 2)).add (q1.smul 2)).add (q2.smul 2)).congr fun d => ?_
  rw [cay_expand]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  module

end

/-! ## Averages -/

/-- The mean of linear parts, written with its components. -/
def mean4 {ι : Type*} (s : Finset ι) (L : ι → ∀ d, Lin (N d)) (d : D) : Lin (N d) :=
  (𝔼 i ∈ s, (L i d).1,𝔼 i ∈ s, (L i d).2.1,𝔼 i ∈ s, (L i d).2.2.1,𝔼 i ∈ s, (L i d).2.2.2)

omit [∀ d, Fintype (N d)] [∀ d, DecidableEq (N d)] [∀ d, Nonempty (N d)] in
theorem mean4_eq {ι : Type*} (s : Finset ι) (L : ι → ∀ d, Lin (N d)) (d : D) : mean4 s L d = 𝔼 i ∈ s, L i d :=
  WilsonTriple.mean4_eq s (fun i (_ : Unit) => L i d) ()

theorem near_mean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {u : ι → ∀ d, Uni (N d)}
    (h : ∀ i ∈ s, Under (fun d => (u i d : Matrix (N d) (N d) ℂ) - 1) A.ε) :
    Under (fun d => (𝔼 i ∈ s, (u i d : Matrix (N d) (N d) ℂ)) - 1) A.ε :=
  (Under.mean s h).congr fun d => by rw [expect_sub_distrib,expect_const hs]

section
variable {ι : Type*} {s : Finset ι} {E : ι → ∀ d, Uni (N d) × Uni (N d) × Uni (N d)} {L : ι → ∀ d, Lin (N d)}

/-- The unitary average of three unitary matrices each. -/
def cay3 (s : Finset ι) (E : ι → ∀ d, Uni (N d) × Uni (N d) × Uni (N d)) (d : D) :
    Uni (N d) × Uni (N d) × Uni (N d) :=
  (cay (𝔼 i ∈ s, ((E i d).1 : Matrix (N d) (N d) ℂ)),cay (𝔼 i ∈ s, ((E i d).2.1 : Matrix (N d) (N d) ℂ)),
    cay (𝔼 i ∈ s, ((E i d).2.2 : Matrix (N d) (N d) ℂ)))

/-- **The average of jets.** -/
theorem Jet.cay (hs : s.Nonempty) (h : ∀ i ∈ s, Jet A (E i) (L i)) :
    Jet A (cay3 s E) fun d => 𝔼 i ∈ s, L i d := by
  suffices h : Jet A (cay3 s E) (mean4 s L) from (funext (mean4_eq s L) : mean4 s L = _) ▸ h
  have n0 := near_mean hs fun i hi => (h i hi).n0
  have n1 := near_mean hs fun i hi => (h i hi).n1
  have n2 := near_mean hs fun i hi => (h i hi).n2
  have k : Under (fun d => (𝔼 i ∈ s, (L i d).1) • A.K d) A.w :=
    (Under.mean s fun i hi => (h i hi).k).congr fun d => mean_smul s _ _
  have l1 : Under (fun d => (𝔼 i ∈ s, (L i d).2.1) - (𝔼 i ∈ s, (L i d).1) • A.K d) A.ρ :=
    (Under.mean s fun i hi => (h i hi).l1).congr fun d => by
      rw [mean_smul,← expect_sub_distrib]
  have l2 : Under (fun d => (𝔼 i ∈ s, (L i d).2.2.1) + (𝔼 i ∈ s, (L i d).1) • A.K d) A.ρ :=
    (Under.mean s fun i hi => (h i hi).l2).congr fun d => by
      rw [mean_smul,← expect_add_distrib]
  have h1 : Under (fun d => (𝔼 i ∈ s, (L i d).2.1) + (𝔼 i ∈ s, (L i d).2.1)ᴴ) A.e1 :=
    (Under.mean s fun i hi => (h i hi).h1).congr fun d => by
      rw [star_expect,← expect_add_distrib]
  have h2 : Under (fun d => (𝔼 i ∈ s, (L i d).2.2.1) + (𝔼 i ∈ s, (L i d).2.2.1)ᴴ) A.e1 :=
    (Under.mean s fun i hi => (h i hi).h2).congr fun d => by
      rw [star_expect,← expect_add_distrib]
  have h3 : Under (fun d => (𝔼 i ∈ s, (L i d).2.2.2) + (𝔼 i ∈ s, (L i d).2.2.2)ᴴ) A.e2 :=
    (Under.mean s fun i hi => (h i hi).h3).congr fun d => by
      rw [star_expect,← expect_add_distrib]
  have b : Under (fun d => 𝔼 i ∈ s, (L i d).2.2.2) A.s := Under.mean s fun i hi => (h i hi).b
  have a1 : Under (fun d => (𝔼 i ∈ s, ((E i d).2.1 : Matrix (N d) (N d) ℂ)) -
      (𝔼 i ∈ s, ((E i d).1 : Matrix (N d) (N d) ℂ)) - 𝔼 i ∈ s, (L i d).2.1) A.e1 :=
    (Under.mean s fun i hi => (h i hi).p1).congr fun d => by
      rw [expect_sub_distrib,expect_sub_distrib]
  have a2 : Under (fun d => (𝔼 i ∈ s, ((E i d).2.2 : Matrix (N d) (N d) ℂ)) -
      (𝔼 i ∈ s, ((E i d).1 : Matrix (N d) (N d) ℂ)) - 𝔼 i ∈ s, (L i d).2.2.1) A.e1 :=
    (Under.mean s fun i hi => (h i hi).p2).congr fun d => by
      rw [expect_sub_distrib,expect_sub_distrib]
  have t1 := half_diff a1 h1
  have t2 := half_diff a2 h2
  have d1 : Under (fun d => (𝔼 i ∈ s, ((E i d).2.1 : Matrix (N d) (N d) ℂ)) -
      (𝔼 i ∈ s, ((E i d).1 : Matrix (N d) (N d) ℂ))) A.w :=
    (Under.mean s fun i hi => (h i hi).d1).congr fun d => by rw [expect_sub_distrib]
  have d2 : Under (fun d => (𝔼 i ∈ s, ((E i d).2.2 : Matrix (N d) (N d) ℂ)) -
      (𝔼 i ∈ s, ((E i d).1 : Matrix (N d) (N d) ℂ))) A.w :=
    (Under.mean s fun i hi => (h i hi).d2).congr fun d => by rw [expect_sub_distrib]
  have dd : Under (fun d => (𝔼 i ∈ s, ((E i d).2.1 : Matrix (N d) (N d) ℂ)) +
      (𝔼 i ∈ s, ((E i d).2.2 : Matrix (N d) (N d) ℂ)) - (2:ℝ) • (𝔼 i ∈ s, ((E i d).1 : Matrix (N d) (N d) ℂ))) A.e0 :=
    (Under.mean s fun i hi => (h i hi).second).congr fun d => by
      simp only [expect_sub_distrib,expect_add_distrib,two_smul]
  have w1 := under_diff d1
  have w2 := under_diff d2
  have Y := under_diffs dd
  have ρ1 (d : D) (n : ℕ) : A.e1 d n ≤ A.ρ d n + A.e1 d n := le_add_of_nonneg_left (A.ρ0 d n)
  have ρ2 (d : D) (n : ℕ) : A.ρ d n ≤ A.ρ d n + A.e1 d n := le_add_of_nonneg_right (A.e1_nonneg d n)
  have sq (d : D) : (𝔼 i ∈ s, ((L i d).1 • A.K d) * ((L i d).1 • A.K d))ᴴ =
      𝔼 i ∈ s, ((L i d).1 • A.K d) * ((L i d).1 • A.K d) := by
    rw [star_expect]
    refine expect_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,A.skew d]
    simp
  have q : Under (fun d => (𝔼 i ∈ s, ((E i d).2.1 : Matrix (N d) (N d) ℂ)) +
      (𝔼 i ∈ s, ((E i d).2.2 : Matrix (N d) (N d) ℂ)) - (2:ℝ) • (𝔼 i ∈ s, ((E i d).1 : Matrix (N d) (N d) ℂ)) -
        (𝔼 i ∈ s, ((L i d).1 • A.K d) * ((L i d).1 • A.K d)) - 𝔼 i ∈ s, (L i d).2.2.2) A.e2 :=
    (Under.mean s fun i hi => (h i hi).q).congr fun d => by
      simp only [expect_sub_distrib,expect_add_distrib,two_smul]
  exact {
    n0 := near_cay n0
    n1 := near_cay n1
    n2 := near_cay n2
    d1 := lip_cay d1
    d2 := lip_cay d2
    second := cay_size w1 w2 Y
    p1 := cay_first (near_res n1) (near_res n0) t1 w1
    p2 := cay_first (near_res n2) (near_res n0) t2 w2
    k := k
    l1 := l1
    l2 := l2
    b := b
    q := cay_second (T := fun d => (𝔼 i ∈ s, (L i d).1) • A.K d) (near_res n0) (near_res n1)
      (near_res n2) w1 w2 k Y
      (((t1.mono ρ1).add ((l1.smul (1/2)).mono ρ2)).congr fun d => by module)
      (((t2.mono ρ1).add ((l2.smul (1/2)).mono ρ2)).congr fun d => by module)
      (half_second sq q h3)
    h1 := h1
    h2 := h2
    h3 := h3 }

/-- The averages of three families of unitary matrices with a common base point. -/
def mid3 (s : Finset ι) (o : ι) (E : ι → ∀ d, Uni (N d) × Uni (N d) × Uni (N d)) (d : D) :
    Uni (N d) × Uni (N d) × Uni (N d) :=
  (mid s o fun i => (E i d).1,mid s o fun i => (E i d).2.1,mid s o fun i => (E i d).2.2)

/-- **Averages with a base point.** -/
theorem Jet.mid {o : ι} (ho : o ∈ s) (h : ∀ i ∈ s, Jet A (E i) (L i)) :
    Jet A (mid3 s o E) fun d => 𝔼 i ∈ s, L i d := by
  have hs : s.Nonempty := ⟨o,ho⟩
  have a := (h o ho).mul (Jet.cay hs fun i hi => (h o ho).inv.mul (h i hi))
  have e : (fun d => L o d + 𝔼 i ∈ s, (-L o d + L i d)) = fun d => 𝔼 i ∈ s, L i d := by
    funext d
    rw [expect_add_distrib,expect_const hs]
    abel
  rw [e] at a
  exact a

end

/-! ## Links -/

/-- Three equal matrices. -/
theorem Jet.same {u : ∀ d, Uni (N d)} (h : Under (fun d => (u d : Matrix (N d) (N d) ℂ) - 1) A.ε) :
    Jet A (fun d => (u d,u d,u d)) fun _ => 0 where
  n0 := h
  n1 := h
  n2 := h
  d1 := (Under.zero A.w).congr fun d => by simp
  d2 := (Under.zero A.w).congr fun d => by simp
  second := (Under.zero _).congr fun d => by simp [two_smul]
  p1 := (Under.zero A.e1).congr fun d => by simp
  p2 := (Under.zero A.e1).congr fun d => by simp
  k := (Under.zero A.w).congr fun d => by simp
  l1 := (Under.zero A.ρ).congr fun d => by simp
  l2 := (Under.zero A.ρ).congr fun d => by simp
  b := (Under.zero A.s).congr fun d => by simp
  q := (Under.zero A.e2).congr fun d => by simp [two_smul]
  h1 := (Under.zero A.e1).congr fun d => by simp
  h2 := (Under.zero A.e1).congr fun d => by simp
  h3 := (Under.zero A.e2).congr fun d => by simp

/-- The linear part of a triple of links. -/
def lin (E : ∀ d, Uni (N d) × Uni (N d) × Uni (N d)) (M : ∀ d, Matrix (N d) (N d) ℂ) (r : D → ℝ) (d : D) : Lin (N d) :=
  (r d,((E d).2.1 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ),
    ((E d).2.2 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ),
    ((E d).2.1 : Matrix (N d) (N d) ℂ) + ((E d).2.2 : Matrix (N d) (N d) ℂ) - (2:ℝ) • ((E d).1 : Matrix (N d) (N d) ℂ) -
      (r d • M d) * (r d • M d))

/-- **Links.** Three unitary matrices close to 1, whose differences are nearly r K, -r K and (r K)², form a jet. -/
theorem Jet.edge {E : ∀ d, Uni (N d) × Uni (N d) × Uni (N d)} {r : D → ℝ}
    (n0 : Under (fun d => ((E d).1 : Matrix (N d) (N d) ℂ) - 1) A.ε)
    (n1 : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) - 1) A.ε)
    (n2 : Under (fun d => ((E d).2.2 : Matrix (N d) (N d) ℂ) - 1) A.ε)
    (k : Under (fun d => r d • A.K d) A.w)
    (l1 : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ) - r d • A.K d) A.ρ)
    (l2 : Under (fun d => ((E d).2.2 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ) + r d • A.K d) A.ρ)
    (b : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) + ((E d).2.2 : Matrix (N d) (N d) ℂ) -
      (2:ℝ) • ((E d).1 : Matrix (N d) (N d) ℂ) - (r d • A.K d) * (r d • A.K d)) A.s) :
    Jet A E (lin E A.K r) := by
  let X (d : D) : Matrix (N d) (N d) ℂ := ((E d).2.1 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ)
  let Y (d : D) : Matrix (N d) (N d) ℂ := ((E d).2.2 : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ)
  let M (d : D) : Matrix (N d) (N d) ℂ := r d • A.K d
  have Xw : Under X A.w := ((l1.mono A.ρw).add k).congr fun d => by simp only [X]; abel
  have Yw : Under Y A.w := ((l2.mono A.ρw).sub k).congr fun d => by simp only [Y]; abel
  have Xε : Under X A.ε := (n1.sub n0).congr fun d => by simp only [X]; abel
  have Yε : Under Y A.ε := (n2.sub n0).congr fun d => by simp only [Y]; abel
  have n0' := n0.star
  have one {Z : ∀ d, Matrix (N d) (N d) ℂ} {v : ∀ d, Uni (N d)}
      (e : ∀ d, Z d = (v d : Matrix (N d) (N d) ℂ) - ((E d).1 : Matrix (N d) (N d) ℂ))
      (Zw : Under Z A.w) (Zε : Under Z A.ε) : Under (fun d => Z d + (Z d)ᴴ) A.e1 := by
    have a := (n0'.mul Zw).neg
    have b := (Zw.star.mul n0).mono (o' := A.e1) fun d n => (twin_comm _ _ d n).le
    have c := Zε.star.mul Zw
    exact ((a.sub b).sub c).congr fun d => by rw [e,uni_change]
  have dd : Under (fun d => ((E d).2.1 : Matrix (N d) (N d) ℂ) + ((E d).2.2 : Matrix (N d) (N d) ℂ) -
      (2:ℝ) • ((E d).1 : Matrix (N d) (N d) ℂ)) A.e0 :=
    (((k.mul k).mono A.ww_le).add (b.mono A.s_le)).congr fun d => by abel
  have XY : Under (fun d => X d + Y d) A.e0 := dd.congr fun d => by
    simp only [X,Y]
    rw [two_smul]
    abel
  have hM (d : D) : (M d)ᴴ = -M d := by
    simp only [M]
    rw [Matrix.conjTranspose_smul,A.skew,star_trivial,smul_neg]
  have sq {Z R : ∀ d, Matrix (N d) (N d) ℂ} {σ : ℝ} (hσ : σ^2 = 1) (e : ∀ d, Z d = σ • M d + R d)
      (Zw : Under Z A.w) (Rρ : Under R A.ρ) : Under (fun d => (Z d)ᴴ * Z d + M d * M d) A.e2 := by
    have a := (Rρ.star.mul Zw).mono (o' := twin A.w A.ρ) fun d n => (twin_comm _ _ d n).le
    have b := (((k.smul σ).neg).mul Rρ)
    refine ((a.add b).mono A.wρ_le).congr fun d => ?_
    have z : (Z d)ᴴ = -(σ • M d) + (R d)ᴴ := by
      rw [e,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hM,star_trivial,smul_neg]
    have t : (σ • M d) * (σ • M d) = M d * M d := by
      rw [smul_mul_smul_comm,← pow_two,hσ,one_smul]
    rw [z,add_mul]
    nth_rw 1 [e d]
    rw [neg_mul,mul_add,t]
    simp only [M,neg_mul]
    abel
  refine ⟨n0,n1,n2,Xw,Yw,dd,?_,?_,k,l1,l2,b,?_,one (fun _ => rfl) Xw Xε,one (fun _ => rfl) Yw Yε,?_⟩
  · exact (Under.zero A.e1).congr fun d => by simp [lin]
  · exact (Under.zero A.e1).congr fun d => by simp [lin]
  · exact (Under.zero A.e2).congr fun d => by simp [lin]
  · have a := ((n0'.mul XY).mono A.ε0_le).neg
    have a' := (((XY.star.mul n0).mono (o' := twin A.ε A.e0)
      fun d n => (twin_comm _ _ d n).le).mono A.ε0_le)
    have c := sq (σ := 1) (by norm_num) (Z := X) (R := fun d => X d - M d)
      (fun d => by rw [one_smul]; abel) Xw l1
    have c' := sq (σ := -1) (by norm_num) (Z := Y) (R := fun d => Y d + M d)
      (fun d => by rw [neg_smul,one_smul]; abel) Yw l2
    refine (((a.sub a').sub c).sub c').congr fun d => ?_
    have u1 := uni_change (E d).1 (E d).2.1
    have u2 := uni_change (E d).1 (E d).2.2
    have hs : ((M d) * (M d))ᴴ = M d * M d := by
      rw [Matrix.conjTranspose_mul,hM,neg_mul_neg]
    have es : (lin E A.K r d).2.2.2 = X d + Y d - M d * M d := by
      simp only [lin,X,Y,M]
      rw [two_smul]
      abel
    rw [es,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,hs]
    change X d + (X d)ᴴ = -((((E d).1 : Matrix (N d) (N d) ℂ) - 1)ᴴ * X d) -
      (X d)ᴴ * (((E d).1 : Matrix (N d) (N d) ℂ) - 1) - (X d)ᴴ * X d at u1
    change Y d + (Y d)ᴴ = -((((E d).1 : Matrix (N d) (N d) ℂ) - 1)ᴴ * Y d) -
      (Y d)ᴴ * (((E d).1 : Matrix (N d) (N d) ℂ) - 1) - (Y d)ᴴ * Y d at u2
    have e : X d + Y d - M d * M d + ((X d)ᴴ + (Y d)ᴴ - M d * M d) =
        (X d + (X d)ᴴ) + (Y d + (Y d)ᴴ) - M d * M d - M d * M d := by abel
    rw [e,u1,u2,mul_add,add_mul]
    abel

/-! ## Groups of jets -/

/-- The triples which form a jet with some linear part. -/
def jets (A : Scale D N) : Subgroup (∀ d, Uni (N d) × Uni (N d) × Uni (N d)) where
  carrier := {E | ∃ L, Jet A E L}
  one_mem' := ⟨_,Jet.one⟩
  mul_mem' := fun ⟨_,h⟩ ⟨_,g⟩ => ⟨_,h.mul g⟩
  inv_mem' := fun ⟨_,h⟩ => ⟨_,h.inv⟩

/-- The triples which form a jet with the linear part 0. -/
def still (A : Scale D N) : Subgroup (∀ d, Uni (N d) × Uni (N d) × Uni (N d)) where
  carrier := {E | Jet A E fun _ => 0}
  one_mem' := Jet.one
  mul_mem' := fun h g => by
    have a := Jet.mul h g
    simp only [add_zero] at a
    exact a
  inv_mem' := fun h => by
    have a := Jet.inv h
    simp only [neg_zero] at a
    exact a

end
end Theory.WilsonJet
