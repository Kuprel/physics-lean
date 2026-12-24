import math.WilsonSlipLevel
import math.WilsonClimbLevel
import math.WilsonClimbMean
import math.WilsonChainLevel
import math.WilsonBeakLevel
import math.WilsonSquareFine
import math.WilsonTwistFine
import math.WilsonTwistNext
/-!
# The lines of all levels, with constants which do not depend on the number of colours

Let λ = N²/β, let B = 2m+1 and Q = 2^n. The plaquettes of the lines of the level J are at most a constant times Q² √(λ B^J)
in the norm of level n, as long as Q^8 λ B^J is small, and the lines in two neighbouring slices differ by at most a constant
times Q √λ (`Limit.levels_fine`). The constants depend only on m and on the dimension.

The proof is an induction over the levels. In the step from j to j+1 the difference of the two families of lines is
bounded by D Q^6 λ B^(j+1). The gain by reflection is the part 1/(8Q) of the main term. The number D is chosen so large that
this gain covers the terms of the second order, and then λ B^j so small that it covers all others (`gain_number`).
-/

set_option autoImplicit false

namespace Theory.WilsonEveryFine
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonField Theory.WilsonMesh Theory.WilsonKnit Theory.WilsonFat Theory.WilsonTwist
open Theory.WilsonBeak Theory.WilsonSlack
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonFineLine
open scoped Matrix BigOperators
noncomputable section

/-! ## Numbers -/

/-- The gain by reflection covers all terms of a higher order. -/
theorem gain_number {Q D H T s B e : ℝ} (hQ : 1 ≤ Q) (D0 : 0 ≤ D) (H0 : 0 ≤ H) (s0 : 0 ≤ s) (B0 : 0 ≤ B)
    (hr : Q^4*s ≤ e) (e1 : e ≤ 1) (h1 : 65536*(H*e) ≤ 1) (h2 : 1048576*(D*e) ≤ 1) (hT : 16*T ≤ D) :
    B*(1 - 1/(8*Q))*(D*(Q^6*s^2)) + 8*B*(H*((2*Q)^2*s)*(D*((2*Q)^6*s^2)) + (D*((2*Q)^6*s^2))^2) +
      T*(Q^5*(B*s^2)) ≤ D*(Q^6*(B*s^2)) := by
  have Q0 : 0 < Q := by linarith only [hQ]
  have e0 : 0 ≤ e := (by positivity : 0 ≤ Q^4*s).trans hr
  let q := Q^5*(B*s^2)
  have q0 : 0 ≤ q := by positivity
  have a1 : B*(1 - 1/(8*Q))*(D*(Q^6*s^2)) = D*(Q^6*(B*s^2)) - D*q/8 := by
    simp only [q]
    field_simp
  have b : Q^3*s ≤ e := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (by norm_num)) s0).trans hr
  have b' : Q^7*s^2 ≤ e := by
    calc Q^7*s^2 ≤ Q^8*s^2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (by norm_num)) (sq_nonneg s)
      _ = (Q^4*s)^2 := by ring
      _ ≤ e^2 := pow_le_pow_left₀ (by positivity) hr 2
      _ ≤ e := by nlinarith only [e0,e1]
  have a2 : 8*B*(H*((2*Q)^2*s)*(D*((2*Q)^6*s^2))) = 2048*(H*(Q^3*s))*(D*q) := by
    simp only [q]
    ring
  have a3 : 8*B*(D*((2*Q)^6*s^2))^2 = 32768*(D*(Q^7*s^2))*(D*q) := by
    simp only [q]
    ring
  have dq : 0 ≤ D*q := mul_nonneg D0 q0
  have c2 : 2048*(H*(Q^3*s))*(D*q) ≤ 1/32*(D*q) := by
    refine mul_le_mul_of_nonneg_right ?_ dq
    have := mul_le_mul_of_nonneg_left b H0
    linarith only [this,h1]
  have c3 : 32768*(D*(Q^7*s^2))*(D*q) ≤ 1/32*(D*q) := by
    refine mul_le_mul_of_nonneg_right ?_ dq
    have := mul_le_mul_of_nonneg_left b' D0
    linarith only [this,h2]
  have c4 : T*(Q^5*(B*s^2)) ≤ D*q/16 := by
    have := mul_le_mul_of_nonneg_right hT q0
    simp only [q] at this ⊢
    linarith only [this]
  rw [mul_add,a1,a2,a3]
  linarith only [c2,c3,c4]

/-- The bounds of all terms in one step. -/
theorem step_number {Q D H T₀ M s r E x B e : ℝ} {j : ℕ} (hQ : 1 ≤ Q) (D0 : 0 ≤ D) (H0 : 0 ≤ H) (T0 : 0 ≤ T₀)
    (x0 : 0 ≤ x) (B0 : 0 ≤ B) (hs : s = √(x*B^j)) (hr : r = √(x*B^(j+1))) (he : Q^4*s ≤ e) (e1 : e ≤ 1)
    (h1 : 65536*(H*e) ≤ 1) (h2 : 1048576*(D*e) ≤ 1) (hT : 16*(T₀*(E^2+M)) ≤ D) :
    B*(1 - 1/(8*Q))*(D*(Q^6*(x*B^j))) + 8*B*(H*((2*Q)^2*s)*(D*((2*Q)^6*(x*B^j))) + (D*((2*Q)^6*(x*B^j)))^2) +
      T₀*((E*(Q^2*r))^2 + M*(Q^5*(x*B^(j+1)))) ≤ D*(Q^6*(x*B^(j+1))) := by
  have s0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have s2 : s^2 = x*B^j := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have y2 : x*B^(j+1) = B*s^2 := by
    rw [s2,pow_succ]
    ring
  have r2 : r^2 = B*s^2 := by rw [hr,Real.sq_sqrt (by positivity),y2]
  have key := gain_number hQ D0 H0 s0 B0 he e1 h1 h2 hT
  rw [y2,← s2]
  refine le_trans (add_le_add_right ?_ _) key
  have a : (E*(Q^2*r))^2 ≤ E^2*(Q^5*(B*s^2)) := by
    calc (E*(Q^2*r))^2 = E^2*(Q^4*r^2) := by ring
      _ = E^2*(Q^4*(B*s^2)) := by rw [r2]
      _ ≤ E^2*(Q^5*(B*s^2)) := by
        have : Q^4 ≤ Q^5 := pow_le_pow_right₀ hQ (by norm_num)
        gcongr
  calc T₀*((E*(Q^2*r))^2 + M*(Q^5*(B*s^2))) ≤ T₀*(E^2*(Q^5*(B*s^2)) + M*(Q^5*(B*s^2))) := by gcongr
    _ = T₀*(E^2+M)*(Q^5*(B*s^2)) := by ring

/-- The bound at a distance of at most B^n. -/
theorem distance_number {S q x B : ℝ} {n : ℕ} {t : ℝ} (hS : 0 ≤ S) (hq : 0 ≤ q) (x0 : 0 ≤ x) (ht : t ≤ B^n) :
    S*(q*√x)*√t ≤ S*(q*√(x*B^n)) := by
  have : √x*√t ≤ √(x*B^n) := by
    rw [← Real.sqrt_mul x0]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht x0)
  calc S*(q*√x)*√t = S*(q*(√x*√t)) := by ring
    _ ≤ _ := by gcongr

section
variable {m i j n : ℕ} {D ε x : ℝ}

/-- A lower level. -/
theorem fit_below (h : Fit m ε x j n) (x0 : 0 ≤ x) (k : i ≤ j) : Fit m ε x i n := by
  refine le_trans ?_ h
  have B1 : (1:ℝ) ≤ 2*m+1 := by linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have : (2*m+1:ℝ)^i ≤ (2*m+1)^j := pow_le_pow_right₀ B1 k
  gcongr

/-- A term of the second order is at most a term of the first order. -/
theorem second_number (D0 : 0 ≤ D) (hD : D*√ε ≤ 1) (x0 : 0 ≤ x) (h : Fit m ε x i n) :
    D*((2^n)^6*(x*(2*m+1)^i)) ≤ (2^n)^2*√(x*(2*m+1)^i) := by
  have k := h.small
  set r := √(x*(2*m+1)^i) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : x*(2*m+1)^i = r^2 := by rw [hr,Real.sq_sqrt (by positivity)]
  rw [r2]
  calc D*((2^n)^6*r^2) = D*((2^n)^4*r)*((2^n)^2*r) := by ring
    _ ≤ D*√ε*((2^n)^2*r) := by gcongr
    _ ≤ 1*((2^n)^2*r) := by gcongr
    _ = (2^n)^2*r := one_mul _

end

/-! ## The bounds for one level -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] [MeasurableSpace G]

/-- The lines of level i at a distance of at most B^i. -/
def Dragged (R : Colour G N) (P : Measure (Cell → G)) (m : ℕ) (U ε x : ℝ) (i : ℕ) : Prop :=
  ∀ a c : Axis, c ≠ a → ∀ n : ℕ, Fit m ε x i n → ∀ s : ℤ, |s| ≤ wide m ^ i →
    Fine P n (fun y => dragged a c m i (field R y) 0 s) (U*((2^n)^2*√(x*(2*m+1)^i)))

/-- The paths of a block of level j+1 at a distance of at most B^(j+1), one norm level higher. -/
def Slacks (R : Colour G N) (P : Measure (Cell → G)) (m : ℕ) (S ε x : ℝ) (j : ℕ) : Prop :=
  ∀ (a : Axis) (n : ℕ), Fit m ε x j n → ∀ s : ℤ, |s| ≤ wide m ^ (j+1) → ∀ b ∈ brick (others a) m,
    Fine P (n+1) (fun y => (slack a m j (field R y) 0 b s : Matrix N N ℂ) - 1) (S*((2^n)^2*√(x*(2*m+1)^(j+1))))

/-- The mean over the paths of a block. -/
def Means (R : Colour G N) (P : Measure (Cell → G)) (m : ℕ) (M ε x : ℝ) (j : ℕ) : Prop :=
  ∀ (a : Axis) (n : ℕ), Fit m ε x j n →
    Fine P n (fun y => 𝔼 b ∈ brick (others a) m, ((slack a m j (field R y) 0 b (wide m ^ (j+1)) : Matrix N N ℂ) - 1))
      (M*((2^n)^5*(x*(2*m+1)^(j+1))))

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
  [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {m i j n : ℕ} {U D ε x : ℝ}

omit [Extra] in
theorem wide_real (m n : ℕ) : ((wide m ^ n : ℤ) : ℝ) = (2*m+1)^n := by
  unfold wide
  push_cast
  ring

/-- The plaquettes of the symmetric lines. -/
theorem hub_bound (h : Limit R ν β P) (x0 : 0 ≤ x) (D0 : 0 ≤ D) (hD : D*√ε ≤ 1) (d : Dragged R P m U ε x i)
    (t : Turned R P m D ε x i) (fit : Fit m ε x i n) (v : Axis → ℤ) (c c' : Axis) :
    Fine P n (fun y => plaq (knits univ m i (field R y)) v c c') ((3*U+4)*((2^n)^2*√(x*(2*m+1)^i))) :=
  (h.hub_fine (fun a c hc s hs => d a c hc n fit s hs)
    (fun a c => (t a c n fit 0).mono (second_number D0 hD x0 fit)) v c c').mono (le_of_eq (by ring))

/-- The plaquettes of the lines of type a. -/
theorem type_bound (h : Limit R ν β P) (x0 : 0 ≤ x) (D0 : 0 ≤ D) (hD : D*√ε ≤ 1) (d : Dragged R P m U ε x i)
    (t : Turned R P m D ε x i) : Tame R P m (7*U+8) ε x i := fun a n fit v c hc c' hc' =>
  (h.type_fine (fun a c hc s hs => d a c hc n fit s hs)
    (fun a c => (t a c n fit 0).mono (second_number D0 hD x0 fit)) a v hc hc').mono (le_of_eq (by ring))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G] in
/-- At the level 0 the two families agree. -/
theorem turned_zero [CompactSpace G] [OpensMeasurableSpace (Cell → G)] [IsProbabilityMeasure P] (x0 : 0 ≤ x)
    (D0 : 0 ≤ D) : Turned R P m D ε x 0 := fun a c n _ X => by
  refine (Fine.zero.mono (by positivity)).of_eq fun y => ?_
  rw [skewed,twist_zero,sub_self]

end

/-! ## The step to the next level -/

/-- **The step from the level j to the level j+1.** -/
theorem turned_succ [Extra] {m : ℕ} (hm : 2^40 ≤ 2*m+1) {U S M : ℝ} (hU : 0 ≤ U) (hS : 0 ≤ S) (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 < D ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ D*√ε₁ ≤ 1 ∧ ∀ {ε : ℝ}, ε ≤ ε₁ →
      ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
        [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
        {P : Measure (Cell → G)}, Limit R ν β P → ∀ {x : ℝ}, 0 ≤ x → ∀ {j : ℕ},
        (∀ i ≤ j, Dragged R P m U ε x i) → (∀ i ≤ j, Turned R P m D ε x i) → Slacks R P m S ε x j →
        Means R P m M ε x j → Turned R P m D ε x (j+1) := by
  obtain ⟨T₀,T0,step⟩ := Limit.twist_fine m
  obtain ⟨Cb,cb,beaks⟩ := Limit.beak_fine m
  let H : ℝ := Cb*(3*U+4)
  have H0 : 0 < H := by positivity
  let E : ℝ := 4*(3*U+4) + 4 + 4*U + S
  let D : ℝ := 16*(T₀*(E^2+M)) + 1
  have D1 : 0 < D := by positivity
  let W : ℝ := 1 + 65536*H + 1048576*D
  have W0 : 0 < W := by positivity
  have rW : √((1/W)^2) = 1/W := Real.sqrt_sq (by positivity)
  have DW : D*(1/W) ≤ 1 := by
    rw [mul_one_div,div_le_one W0]
    simp only [W]
    linarith only [H0,D1]
  refine ⟨D,D1,(1/W)^2,by positivity,by rw [rW]; exact DW,?_⟩
  intro ε hε G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h x x0 j d t sl me
  have := h.prob
  have e : √ε ≤ 1/W := (Real.sqrt_le_sqrt hε).trans_eq rW
  have frac {z : ℝ} (z0 : 0 ≤ z) (hz : z ≤ W) : z*√ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left e z0).trans (by rwa [mul_one_div,div_le_one W0])
  have e1 : √ε ≤ 1 := by
    have := frac zero_le_one (by simp only [W]; linarith only [H0,D1])
    rwa [one_mul] at this
  have De : D*√ε ≤ 1 := frac D1.le (by simp only [W]; linarith only [H0,D1])
  have He : 65536*(H*√ε) ≤ 1 := by
    have := frac (z := 65536*H) (by positivity) (by simp only [W]; linarith only [D1])
    linarith only [this]
  have De' : 1048576*(D*√ε) ≤ 1 := by
    have := frac (z := 1048576*D) (by positivity) (by simp only [W]; linarith only [H0])
    linarith only [this]
  have hB : (2:ℝ)^40 ≤ 2*m+1 := by exact_mod_cast hm
  have B4 : (4:ℝ) ≤ 2*m+1 := le_trans (by norm_num) hB
  have B1 : (1:ℝ) ≤ 2*m+1 := le_trans (by norm_num) B4
  have m3 : 3 ≤ m := by omega
  -- the statement at the origin
  have main (a c : Axis) (n : ℕ) (fit : Fit m ε x (j+1) n) :
      Fine P n (fun y => skewed a c m (j+1) (field R y) 0) (D*((2^n)^6*(x*(2*m+1)^(j+1)))) := by
    have f2 : Fit m ε x j (n+1) := fit.twice hm x0
    have f1 : Fit m ε x j n := f2.lower x0 n.le_succ
    have Q1 : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
    have two : (2:ℝ)^(n+1) = 2*2^n := by rw [pow_succ]; ring
    set s : ℝ := √(x*(2*m+1)^j) with hs
    set r : ℝ := √(x*(2*m+1)^(j+1)) with hr
    have s0 : 0 ≤ s := Real.sqrt_nonneg _
    have sr : s ≤ r := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 (Nat.le_succ j)) x0)
    have K : ((2:ℝ)^(n+1))^2*s ≤ 4*((2^n)^2*r) := by
      rw [two]
      calc (2*(2:ℝ)^n)^2*s = 4*((2^n)^2*s) := by ring
        _ ≤ 4*((2^n)^2*r) := by gcongr
    have K0 : 0 ≤ ((2:ℝ)^n)^2*r := by positivity
    -- the reflection
    have beak : Fine P (n+1) (fun y => (beak univ m c j (field R y) 0 : Matrix N N ℂ) -
        (hub m j c (field R y) 0 : Matrix N N ℂ)) (H*((2*2^n)^2*s)) := by
      have a := beaks h (A := univ) (mem_univ c) (j := j) (n := n+1)
        (δ := fun i => (3*U+4)*((2^(n+1))^2*√(x*(2*m+1)^i))) (fun i hi c _ c' _ =>
          hub_bound h x0 D1.le De (d i hi.le) (t i hi.le) (fit_below f2 x0 hi.le) 0 c c') 0
      refine a.mono ?_
      rw [← mul_sum,← mul_sum,two]
      have r := mul_le_mul_of_nonneg_left (WilsonSquares.root_sum (x := x) B4 j)
        (by positivity : 0 ≤ Cb*(3*U+4)*(2*(2:ℝ)^n)^2)
      simp only [H]
      linarith only [r]
    have fold (X : Axis → ℤ) := h.chain_fine (span_nonneg m j) (by have := span_eq m j; omega) (twist_beam a m j c)
      (hub_beam m j c) (beak_cone univ m c j) m3 (t j le_rfl a c n f1 0) (t j le_rfl a c (n+1) f2 0) beak X
    -- the bounds of the first order, one norm level higher
    have key := step h (a := a) (j := j) (n := n) (η := E*((2^n)^2*r))
      (fun c c' => (hub_bound h x0 D1.le De (d j le_rfl) (t j le_rfl) f2 0 c c').mono ?_)
      (fun c => ((t j le_rfl a c (n+1) f2 0).mono (second_number D1.le De x0 f2)).mono ?_)
      (fun c hc z hz => (d j le_rfl a c hc (n+1) f2 z hz).mono ?_)
      (fun z hz b hb => (sl a n f1 z hz b hb).mono ?_) (me a n f1) c fold
    · refine key.mono (le_trans (le_of_eq ?_) (step_number (s := s) (r := r) (e := √ε) (E := E) Q1 D1.le H0.le T0.le x0
        (zero_le_one.trans B1) hs hr f1.small e1 He De' (by simp only [D]; linarith only)))
      rw [two]
    · have := mul_le_mul_of_nonneg_left K (by positivity : 0 ≤ 3*U+4)
      refine this.trans ?_
      simp only [E]
      have u : 0 ≤ (4 + 4*U + S)*((2^n)^2*r) := by positivity
      linarith only [u]
    · refine K.trans ?_
      simp only [E]
      have u : 0 ≤ (4*(3*U+4) + 4*U + S)*((2^n)^2*r) := by positivity
      linarith only [u]
    · have := mul_le_mul_of_nonneg_left K hU
      refine this.trans ?_
      simp only [E]
      have u : 0 ≤ (4*(3*U+4) + 4 + S)*((2^n)^2*r) := by positivity
      linarith only [u]
    · simp only [E]
      have u : 0 ≤ (4*(3*U+4) + 4 + 4*U)*((2^n)^2*r) := by positivity
      linarith only [u]
  intro a c n fit X
  exact (h.fine_move (F := fun y => skewed a c m (j+1) y 0) (main a c n fit) X).of_eq fun y => by
    rw [skewed_shift,zero_add]

/-! ## All levels -/

/-- **All levels.** -/
theorem _root_.Theory.WilsonVacuum.Limit.levels_fine [Extra] {m : ℕ} (hm : 2^40 ≤ 2*m+1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
        [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
        {P : Measure (Cell → G)}, Limit R ν β P → 0 < β → ∀ J : ℕ,
        Tame R P m C₀ ε ((Fintype.card N : ℝ)^2/β) J ∧ Slips R P m C₁ ε ((Fintype.card N : ℝ)^2/β) J := by
  obtain ⟨C₁,p1,slip⟩ := Limit.slip_fine
  obtain ⟨Cd,pd,far⟩ := Limit.drag_fine
  obtain ⟨Cs,ps,paths⟩ := Limit.slack_fine m
  obtain ⟨D,D0,ε₁,e1,hD,next⟩ := turned_succ hm (by positivity : 0 ≤ Cd*C₁) (by positivity : 0 ≤ Cs*C₁)
    (by positivity : 0 ≤ 200*(Cs*C₁)^2)
  obtain ⟨ε₀,e0,one⟩ := slip hm (by positivity : 0 ≤ 7*(Cd*C₁)+8)
  refine ⟨7*(Cd*C₁)+8,by positivity,C₁,p1,min ε₀ ε₁,lt_min e0 e1,?_⟩
  intro G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h hβ
  have := h.prob
  set ε := min ε₀ ε₁ with hε
  set x : ℝ := (Fintype.card N : ℝ)^2/β with hx
  have ε0 : 0 < ε := lt_min e0 e1
  have x0 : 0 ≤ x := by positivity
  have De : D*√ε ≤ 1 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) D0.le).trans hD
  have slips (J : ℕ) (t : ∀ i < J, Tame R P m (7*(Cd*C₁)+8) ε x i) : Slips R P m C₁ ε x J :=
    one ε0 (min_le_left _ _) h hβ t
  have drags (J : ℕ) (s : Slips R P m C₁ ε x J) : Dragged R P m (Cd*C₁) ε x J := by
    intro a c hc n fit z hz
    have zr : |(z:ℝ)| ≤ (2*m+1:ℝ)^J := by
      rw [← wide_real]
      exact_mod_cast hz
    exact (far h x0 s hc fit z 0).mono (distance_number (by positivity) (by positivity) x0 zr)
  have slacks (j : ℕ) (s : Slips R P m C₁ ε x j) : Slacks R P m (Cs*C₁) ε x j := by
    intro a n fit z hz b hb
    have zr : |(z:ℝ)| ≤ (2*m+1:ℝ)^(j+1) := by
      rw [← wide_real]
      exact_mod_cast hz
    exact (paths h x0 s fit z 0 b hb).mono (distance_number (by positivity) (by positivity) x0 zr)
  have means (j : ℕ) (s : Slips R P m C₁ ε x j) : Means R P m (200*(Cs*C₁)^2) ε x j := by
    intro a n fit
    have w : (((2*m+1)^(j+1) : ℕ) : ℤ) = wide m ^ (j+1) := by
      unfold wide
      push_cast
      ring
    have k := h.mean_fine (a := a) (m := m) (j := j) (n := n) (L := (2*m+1)^(j+1)) (A := Cs*C₁*((2^n)^2*√x))
      (fun s' _ X b hb => (paths h x0 s fit s' X b hb).mono (le_of_eq (by
        rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg s')]))) ((2*m+1)^(j+1)) le_rfl 0
    rw [w] at k
    refine k.mono (le_of_eq ?_)
    have r := Real.sq_sqrt x0
    push_cast
    calc 200*(2^n*(Cs*C₁*((2^n)^2*√x))^2)*(2*(m:ℝ)+1)^(j+1) =
        200*(Cs*C₁)^2*((2^n)^5*((√x)^2*(2*m+1)^(j+1))) := by ring
      _ = _ := by rw [r]
  have all (J : ℕ) : Tame R P m (7*(Cd*C₁)+8) ε x J ∧ Turned R P m D ε x J := by
    induction J using Nat.strong_induction_on with
    | _ J ih =>
      have sl (i : ℕ) (hi : i ≤ J) : Slips R P m C₁ ε x i :=
        slips i fun i' h' => (ih i' (h'.trans_le hi)).1
      have dr (i : ℕ) (hi : i ≤ J) := drags i (sl i hi)
      have tu : Turned R P m D ε x J := by
        rcases J with _ | j
        · exact turned_zero x0 D0.le
        · have s := sl j (Nat.le_succ j)
          exact next (min_le_right _ _) h x0 (fun i hi => dr i (hi.trans (Nat.le_succ j)))
            (fun i hi => (ih i (Nat.lt_succ_of_le hi)).2) (slacks j s) (means j s)
      exact ⟨type_bound h x0 D0.le De (dr J le_rfl) tu,tu⟩
  exact fun J => ⟨(all J).1,slips J fun i _ => (all i).1⟩

end
end Theory.WilsonEveryFine
