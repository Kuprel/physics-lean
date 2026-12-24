import math.WilsonTwistClimb

/-!
# The lines of all levels

The plaquettes of the lines of the level J are at most a constant times k³ √(λ B^J) in L^(2k), as
long as k^κ λ B^J is small, and the lines in two neighbouring slices differ by at most a constant
times k² √λ (`Limit.levels`). The proof is an induction over the levels.
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonFat Theory.WilsonKnit Theory.WilsonTwist Theory.WilsonSlip
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [MeasurableSpace G] {R : Colour G N} {P : Measure (Cell → G)} {m κ : ℕ} {D ε x : ℝ}

/-- At the level 0 the two families agree. -/
theorem turned_zero (x0 : 0 ≤ x) (D0 : 0 ≤ D) : Turned R P m κ D ε x 0 := fun a c k _ _ => by
  refine (Small.zero.mono (by positivity)).of_eq fun y => ?_
  rw [skew,twist_zero,sub_self,norm_zero]

end

/-- **All levels.** -/
theorem _root_.Theory.WilsonVacuum.Limit.levels [Extra] (N : Type) [Fintype N] [DecidableEq N]
    [Nonempty N] {κ m : ℕ} (hκ : 10 ≤ κ) (hm : 256^κ ≤ 2*m+1) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
      {P : Measure (Cell → G)}, Limit R ν β P → 0 < β → ∀ J : ℕ,
      Tame R P m κ C₀ ε (1/β) J ∧ Slips R P m κ C₁ ε (1/β) J := by
  have m3 : 3 ≤ m := by
    have : 256^1 ≤ 256^κ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨C₁,p1,slip⟩ := Limit.slip N
  obtain ⟨Cd,pd,far⟩ := slips_drag N
  obtain ⟨Cs,ps,paths⟩ := slips_slack N m
  obtain ⟨Cm,pm,means⟩ := slips_mean N m
  obtain ⟨D,D0,ε₁,e1,hD,next⟩ := turned_succ N m m3 (by positivity : 0 ≤ Cd*C₁)
    (by positivity : 0 ≤ Cs*C₁) (by positivity : 0 ≤ Cm*C₁^2)
  obtain ⟨ε₀,e0,one⟩ := slip (by omega : 8 ≤ κ) hm (by positivity : 0 ≤ 7*(Cd*C₁)+8)
  refine ⟨7*(Cd*C₁)+8,by positivity,C₁,p1,min ε₀ ε₁,lt_min e0 e1,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h hβ
  set ε := min ε₀ ε₁ with hε
  have ε0 : 0 < ε := lt_min e0 e1
  have x0 : 0 ≤ 1/β := by positivity
  have De : D*√ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) D0.le).trans hD
  have slips (J : ℕ) (t : ∀ i < J, Tame R P m κ (7*(Cd*C₁)+8) ε (1/β) i) :
      Slips R P m κ C₁ ε (1/β) J :=
    fun a c hc k hk fit => one ε0 (min_le_left _ _) h hβ t hc hk fit
  have dragged (J : ℕ) (s : Slips R P m κ C₁ ε (1/β) J) : Dragged R P m κ (Cd*C₁) ε (1/β) J := by
    intro a c hc k hk fit z hz
    have zr : |(z:ℝ)| ≤ (2*m+1:ℝ)^J := by
      rw [← wide_real]
      exact_mod_cast hz
    have n := slack_number (S := Cd*C₁) (by positivity) (Nat.cast_nonneg k : (0:ℝ) ≤ k) x0 zr
    exact (far h s hc hk fit z).mono (le_trans (le_of_eq (by ring)) n)
  have all (J : ℕ) : Tame R P m κ (7*(Cd*C₁)+8) ε (1/β) J ∧ Turned R P m κ D ε (1/β) J := by
    induction J using Nat.strong_induction_on with
    | _ J ih =>
      have sl (i : ℕ) (hi : i ≤ J) : Slips R P m κ C₁ ε (1/β) i :=
        slips i fun i' h' => (ih i' (h'.trans_le hi)).1
      have dr (i : ℕ) (hi : i ≤ J) := dragged i (sl i hi)
      have tu : Turned R P m κ D ε (1/β) J := by
        rcases J with _ | j
        · exact turned_zero x0 D0.le
        · have s := sl j (Nat.le_succ j)
          exact next (min_le_right _ _) hκ hm h x0 (fun i hi => dr i (hi.trans (Nat.le_succ j)))
            (fun i hi => (ih i (Nat.lt_succ_of_le hi)).2)
            (fun a k hk fit z b hb => paths h s hk fit z b hb)
            fun a k hk fit n => means h s x0 hk fit n
      exact ⟨type_level h hκ x0 D0.le De (dr J le_rfl) tu,tu⟩
  exact fun J => ⟨(all J).1,slips J fun i _ => (all i).1⟩

end
end Theory.WilsonSquares
