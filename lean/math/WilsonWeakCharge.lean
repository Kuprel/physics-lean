import math.WilsonNality
import math.WilsonQuadratic
import math.WilsonSharp

/-!
# The string tensions of all charges at weak coupling

Let P be a limit of the Wilson theories of SU(n) on cubic periodic lattices of even side in d ≥ 3
dimensions, with the action of the defining representation. By `special_nality` the string tension
of a representation depends only on its N-ality, and σ₁ denotes the one of the defining
representation. Every irreducible representation has an N-ality (`exists_nality`).

* For n ≤ 3 every irreducible representation has the string tension 0 or σ₁, at every β > 0
  (`special_two_values`). So its string tension is at most σ₁.
* For all n it is at most ⌊n/2⌋ σ₁, if P clusters in the mean along one axis (`special_half`).

With the bounds for σ₁ at weak coupling this gives bounds for all irreducible representations at
once, whatever their dimension is. Put l = n²/β ≤ 1/4 and let D = d - 3. For n ≤ 3 the string
tension of every irreducible representation is at most C l^(d-1) for d ≥ 4 (`small_dim`), at most
7·10²¹ l³ for d = 4 (`small_cube`), and at most C l² for d = 3 (`small_quadratic`). For n ≥ 4 there
is the factor ⌊n/2⌋, and the clustering of P is assumed (`all_dim`, `all_quadratic`).

These are upper bounds. No string tension is shown to be positive.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonTension Theory.WilsonStrongCoupling Theory.SpecialColour
open scoped Matrix
noncomputable section

section
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]

/-- A unitary representation is irreducible if only the scalars commute with it. -/
def Irreducible (S : Colour (SU n) I) : Prop :=
  ∀ M : Matrix I I ℂ, (∀ g, S.ρ g * M = M * S.ρ g) → ∃ c : ℂ, M = c • 1

/-- **Every irreducible representation of SU(n) has an N-ality.** -/
theorem exists_nality [Nonempty I] {S : Colour (SU n) I} (irr : Irreducible S) :
    ∃ k < n, Nality S k := by
  obtain ⟨c,hc⟩ := irr (S.ρ (centre n)) fun g => by
    rw [← map_mul,← map_mul,centre_comm g]
  have u := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have o : (centre n)^n = 1 := by
    refine Subtype.ext ?_
    change (Complex.exp (2*Real.pi*Complex.I/n) • (1 : Mat n))^n = 1
    rw [smul_pow,one_pow,u.pow_eq_one,one_smul]
  have p : c^n = 1 := by
    have a := congrArg S.ρ o
    rw [map_pow,map_one,hc,smul_pow,one_pow] at a
    let i : I := Classical.arbitrary I
    simpa using congrFun (congrFun a i) i
  obtain ⟨k,hk,e⟩ := u.eq_pow_of_pow_eq_one p
  exact ⟨k,hk,by rw [Nality,hc,← e]⟩

end

section
variable [Extra] {n : ℕ} [NeZero n] {β : ℝ} {P : Measure (Cell → SU n)}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {S : Colour (SU n) I}
  (h : Limit (defining n) (haar n) β P) (hb : 0 < β)
include h hb

/-- Representations with N-ality n-1 have the string tension of the defining representation. -/
theorem special_last (a : Nality S (n-1)) : tension S P = tension (defining n) P :=
  (special_nality h hb a nality_dual rfl).trans (special_dual h hb)

/-- **For SU(2) and SU(3) every irreducible representation has the string tension 0 or that of the
defining representation**, at every β > 0 and in every limit P. -/
theorem special_two_values (hn : n ≤ 3) (irr : Irreducible S) :
    tension S P = 0 ∨ tension S P = tension (defining n) P := by
  obtain ⟨k,hk,a⟩ := exists_nality irr
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · left
    refine special_zero h hb ?_
    rw [a,pow_zero,one_smul]
  right
  rcases Nat.lt_or_ge k 2 with l | l
  · obtain rfl : k = 1 := by omega
    exact special_nality h hb a nality_defining rfl
  obtain rfl : k = n-1 := by omega
  exact special_last h hb a

theorem special_le (hn : n ≤ 3) (irr : Irreducible S) :
    tension S P ≤ tension (defining n) P := by
  rcases special_two_values h hb hn irr with e | e
  · exact e.trans_le (tension_nonneg h hb.le)
  exact e.le

/-- **The string tension of every irreducible representation of SU(n) is at most ⌊n/2⌋ times that of
the defining representation**, at every β > 0 for which P clusters in the mean. -/
theorem special_half (cl : Clusters P) (irr : Irreducible S) :
    tension S P ≤ (n/2 : ℕ) * tension (defining n) P := by
  obtain ⟨k,hk,a⟩ := exists_nality irr
  refine (special_min h hb cl hk.le a).trans (mul_le_mul_of_nonneg_right ?_
    (tension_nonneg h hb.le))
  exact_mod_cast (by omega : min k (n-k) ≤ n/2)

/-! ## Weak coupling -/

/-- **SU(2) and SU(3) in dimension 4: the string tension of every irreducible representation is at
most 7·10²¹ l³.** -/
theorem small_cube (dim : Extra.D = 1) (hn : n ≤ 3) (small : 4 * ((n:ℝ)^2/β) ≤ 1)
    (irr : Irreducible S) : tension S P ≤ 7*10^21 * ((n:ℝ)^2/β)^3 := by
  let _ : Deep := { D := Extra.D, pos := by omega }
  have a := h.tension_cube dim hb (by simpa only [Fintype.card_fin] using small)
  rw [Fintype.card_fin] at a
  exact (special_le h hb hn irr).trans a

end

section
variable [Deep] {n : ℕ} [NeZero n] {β : ℝ} {P : Measure (Cell → SU n)}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {S : Colour (SU n) I}
  (h : Limit (defining n) (haar n) β P) (hb : 0 < β)
include h hb

/-- **SU(2) and SU(3) in dimension d ≥ 4: the string tension of every irreducible representation is
at most a constant times l^(d-1).** The constant depends only on d. -/
theorem small_dim (hn : n ≤ 3) (small : 4 * ((n:ℝ)^2/β) ≤ 1) (irr : Irreducible S) :
    tension S P ≤ 10 * (Extra.D+2) * ((n:ℝ)^2/β) *
      (125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((n:ℝ)^2/β))^(Extra.D+1) := by
  have a := h.tension_dim hb (by simpa only [Fintype.card_fin] using small)
  rw [Fintype.card_fin] at a
  exact (special_le h hb hn irr).trans a

/-- **SU(n) in dimension d ≥ 4, if P clusters in the mean.** -/
theorem all_dim (cl : Clusters P) (small : 4 * ((n:ℝ)^2/β) ≤ 1) (irr : Irreducible S) :
    tension S P ≤ (n/2 : ℕ) * (10 * (Extra.D+2) * ((n:ℝ)^2/β) *
      (125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((n:ℝ)^2/β))^(Extra.D+1)) := by
  have a := h.tension_dim hb (by simpa only [Fintype.card_fin] using small)
  rw [Fintype.card_fin] at a
  exact (special_half h hb cl irr).trans (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))

end

/-- **In every dimension d ≥ 3 one constant bounds the string tensions of all irreducible
representations of SU(n) by C l².** For n ≤ 3 this holds in every limit P. For n ≥ 4 it holds if P
clusters in the mean. The constant depends only on n and d. -/
theorem all_quadratic [Extra] (n : ℕ) [NeZero n] : ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 0 < β →
    4 * ((n:ℝ)^2/β) ≤ 1 → ∀ {P : Measure (Cell → SU n)}, Limit (defining n) (haar n) β P →
      n ≤ 3 ∨ Clusters P → ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
        (S : Colour (SU n) I), Irreducible S → tension S P ≤ C * ((n:ℝ)^2/β)^2 := by
  obtain ⟨C,C0,key⟩ := Limit.tension_quadratic (Fin n)
  refine ⟨(n/2 + 1 : ℕ)*C,by positivity,fun {β} hb small {P} h c {I} _ _ _ S irr => ?_⟩
  have a := key h hb (by simpa only [Fintype.card_fin] using small)
  rw [Fintype.card_fin] at a
  have t := tension_nonneg h hb.le
  have b : tension S P ≤ (n/2 + 1 : ℕ) * tension (defining n) P := by
    push_cast
    have m : (0:ℝ) ≤ (n/2 : ℕ) := Nat.cast_nonneg _
    rcases c with c | c
    · have := special_le h hb c irr
      nlinarith only [this,mul_nonneg m t]
    have := special_half h hb c irr
    linarith only [this,t]
  calc _ ≤ _ := b
    _ ≤ (n/2 + 1 : ℕ) * (C * ((n:ℝ)^2/β)^2) := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end
end Theory.WilsonScreening
