import math.WilsonEveryFine
import math.WilsonQuadratic
/-!
# The string tension is at most a constant times λ², uniformly in the number of colours

`Limit.tension_uniform`: in every dimension d ≥ 3 there is one constant C with σ ≤ C λ² for all numbers of colours N, all
compact gauge groups in U(N) and all infinite-volume limits, where λ = N²/β and 4λ ≤ 1. In the normalisation of the
paper the coupling is λ = N/β, since the weight there has no factor 1/N.

For small λ the bound comes from strings of thick lines (`uniform_small`). The norm of level 0 is the Frobenius norm divided
by √N, so the number of colours cancels in the bound `Limit.fat_string`. For all other λ it is the bound for a
single box, `WilsonSharp.box_first`.
-/

set_option autoImplicit false

namespace Theory.WilsonUniform
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonField Theory.WilsonMesh Theory.WilsonKnit Theory.WilsonFat Theory.WilsonBeak Theory.WilsonTension
open Theory.TraceMatrix Theory.WilsonLevel Theory.WilsonFineLine Theory.WilsonEveryFine
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

/-- The bound for small λ. -/
theorem uniform_small [Extra] : ∃ B : ℝ, 0 < B ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
      [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
      {P : Measure (Cell → G)}, Limit R ν β P → 0 < β → 4*((Fintype.card N : ℝ)^2/β) ≤ 1 →
      (Fintype.card N : ℝ)^2/β ≤ η → tension R P * η^2 ≤ B * ((Fintype.card N : ℝ)^2/β)^2 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 2^40 ≤ 2*m+1 :=
    ⟨2^40,(Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_succ _)⟩
  obtain ⟨C₀,c0,C₁,c1,ε,e0,lev⟩ := Limit.levels_fine hm
  obtain ⟨Cb,cb,beaks⟩ := Limit.beak_fine m
  obtain ⟨Cd,cd,far⟩ := Limit.drag_fine
  let W : ℝ := 1 + 16*(Cb*C₀) + 8*(Cd*C₁)
  have W0 : 0 < W := by positivity
  have hB : (4:ℝ) ≤ 2*m+1 := by
    have : 4 ≤ 2*m+1 := le_trans (by norm_num) hm
    exact_mod_cast this
  refine ⟨2*m+1,by linarith only [hB],min ε ((1/W)^2),by positivity,?_⟩
  intro G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h hβ small hx
  have := h.prob
  have n0 : (0:ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  set x : ℝ := (Fintype.card N : ℝ)^2/β with hxdef
  set η := min ε ((1/W)^2) with hη
  have rη : √η ≤ 1/W := (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have x0 : 0 < x := by positivity
  obtain ⟨J,s,s1,h1,h2,h3⟩ := WilsonSquares.choose_level (B := 2*m+1) x0 hx (by linarith only [hB])
  have B1 : (1:ℝ) ≤ 2*m+1 := by linarith only [hB]
  have fit (i : ℕ) (hi : i ≤ J) : Fit m ε x i 0 := by
    unfold Fit
    rw [pow_zero,one_pow,one_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 hi) x0.le).trans (h1.trans (min_le_left _ _))
  -- the two bounds for the string, in the norm of level 0
  have path := beaks h (A := others 1) (c := 0) (mem_others.mpr axis10.symm) (j := J) (n := 0)
    (δ := fun i => C₀*√(x*(2*m+1)^i)) (fun i hi c hc c' hc' =>
      ((lev h hβ i).1 1 0 (fit i hi.le) 0 c hc c' hc').mono (le_of_eq (by rw [pow_zero,one_pow,one_mul]))) 0
  have move := (far h x0.le (lev h hβ J).2 (a := 1) (c := 0) axis10.symm (fit J le_rfl) s 0).mono
    (B := Cd*C₁*(√x*√|((s:ℤ):ℝ)|)) (le_of_eq (by ring))
  set p : ℝ := Cb * ∑ i ∈ range J, C₀*√(x*(2*m+1)^i) with hp
  set q : ℝ := Cd*C₁*(√x*√|((s:ℤ):ℝ)|) with hq
  have p0 : 0 ≤ p := path.nonneg
  have q0 : 0 ≤ q := move.nonneg
  have r1 : √(x*(2*m+1)^J) ≤ 1/W := (Real.sqrt_le_sqrt h1).trans rη
  have r2 : √x*√|((s:ℤ):ℝ)| ≤ 1/W := by
    rw [mul_comm,← Real.sqrt_mul (abs_nonneg _),Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg s)]
    exact (Real.sqrt_le_sqrt h2).trans rη
  have p1 : p ≤ Cb*C₀*(1/W) := by
    rw [hp,← mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((WilsonSquares.root_sum hB J).trans r1) (by positivity)
  have p2 : q ≤ Cd*C₁*(1/W) := mul_le_mul_of_nonneg_left r2 (by positivity)
  have e1 : 8*p + 4*q ≤ 1 := by
    have : (8*(Cb*C₀) + 4*(Cd*C₁))*(1/W) ≤ 1 := by
      rw [mul_one_div,div_le_one W0]
      have a : 0 ≤ Cb*C₀ := by positivity
      have b : 0 ≤ Cd*C₁ := by positivity
      simp only [W]
      linarith only [a,b]
    linarith only [this,p1,p2]
  -- the number of colours cancels
  have loop := h.fat_string hβ small s1 path.frobenius (move.frobenius.of_eq fun y => by
    rw [dragged,zero_add,zero_add])
  have cancel : (1:ℝ) - (8*p + 4*q)^2/2 ≤ 1 * Real.exp (-(tension R P * (2 * (wide m : ℝ)^J * s))) := by
    have e : (Fintype.card N : ℝ) - (8*(√(Fintype.card N)*p) + 4*(√(Fintype.card N)*q))^2/2 =
        Fintype.card N * (1 - (8*p + 4*q)^2/2) := by
      have t := Real.sq_sqrt n0.le
      calc _ = (Fintype.card N : ℝ) - (√(Fintype.card N))^2*(8*p + 4*q)^2/2 := by ring
        _ = _ := by rw [t]; ring
    rw [e] at loop
    rw [one_mul]
    exact le_of_mul_le_mul_left loop n0
  have t := WilsonSquares.rate_number le_rfl (e := 8*p + 4*q) (pow_le_one₀ (by positivity) e1) cancel
  have w : (wide m : ℝ) = 2*m+1 := by
    unfold wide
    push_cast
    ring
  rw [w] at t
  have σ0 := tension_nonneg h hβ.le
  calc tension R P * η^2 ≤ tension R P * (2*(2*m+1)*((2*m+1)^J*s)*x^2) := mul_le_mul_of_nonneg_left h3 σ0
    _ = tension R P * (2*(2*m+1)^J*s) * ((2*m+1)*x^2) := by ring
    _ ≤ 1 * ((2*m+1)*x^2) := mul_le_mul_of_nonneg_right t (by positivity)
    _ = (2*m+1)*x^2 := one_mul _

/-- **The string tension is at most a constant times λ².** The constant depends only on the dimension. It holds for every
number of colours N, for every compact gauge group in U(N) and in every infinite-volume limit. Here λ = N²/β. -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_uniform [Extra] : ∃ C : ℝ, 0 < C ∧
    ∀ {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
      [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
      {P : Measure (Cell → G)}, Limit R ν β P → 0 < β → 4*((Fintype.card N : ℝ)^2/β) ≤ 1 →
      tension R P ≤ C * ((Fintype.card N : ℝ)^2/β)^2 := by
  obtain ⟨B,B0,η,η0,key⟩ := uniform_small
  refine ⟨B/η^2 + 10*(Extra.D+2)/η,by positivity,?_⟩
  intro G N _ _ _ _ _ _ _ _ _ _ _ R ν _ _ β P h hβ small
  have n0 : (0:ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  set l := (Fintype.card N : ℝ)^2/β with hl
  have l0 : 0 < l := by positivity
  have a0 : 0 ≤ B/η^2*l^2 := by positivity
  have b0 : 0 ≤ 10*((Extra.D:ℝ)+2)/η*l^2 := by positivity
  rcases le_or_gt l η with s | s
  · have a := key h hβ small s
    have b : tension R P ≤ B/η^2*l^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact a
    linarith only [b,b0]
  · have a := WilsonSharp.box_first h hβ small le_rfl
    rw [one_pow,mul_one,← hl] at a
    have b : 10*((Extra.D:ℝ)+2)*l ≤ 10*((Extra.D:ℝ)+2)/η*l^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ η0]
      have : l*η ≤ l*l := mul_le_mul_of_nonneg_left s.le l0.le
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 10*((Extra.D:ℝ)+2))
      linarith only [this]
    linarith only [a,b,a0]

end
end Theory.WilsonUniform
