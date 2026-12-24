import math.WilsonSplit

/-!
# The string tension as a function of the character of the centre

Let P be a limit of the Wilson theories on cubic periodic lattices of even side in d ≥ 3 dimensions
(`Limit`), with a compact gauge group G, a faithful unitary representation in the action and any
β > 0. By `Limit.centre_tension` the string
tension of a representation in which the centre acts by scalars is a function σ(χ) of the character
χ of the centre. This module collects its properties:

* σ(1) = 0 (`Limit.centre_zero`) and σ(χ̄) = σ(χ) (`Limit.dual_tension`);
* σ(χχ') ≤ σ(χ) + σ(χ') and σ(χ^m) ≤ m σ(χ), if P clusters in the mean along one axis
  (`Limit.fuse_tension`, `Limit.power_tension`).

So the characters with σ(χ) = 0 form a group. For SU(n) this gives σ_k ≤ min(k,n-k) σ₁ for the
representations with N-ality k (`special_min`), and σ₁ ≤ m σ_k if m k ≡ ±1 modulo n
(`special_lower`). If n is prime, then either all representations with
N-ality k ≠ 0 have a positive string tension, or none of them has (`special_prime`).

It is not proved that a string tension is positive, except at strong coupling.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonTension Theory.WilsonStrongCoupling
open scoped Matrix
noncomputable section

section
variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]

/-- The trivial representation. -/
def plain : Colour G Unit where
  ρ := 1
  cont := continuous_const
  unitary := fun g => by simp

/-- The complex conjugate of a representation. -/
def dual (S : Colour G I) : Colour G I where
  ρ := (RingHom.mapMatrix (starRingEnd ℂ) : Matrix I I ℂ →+* Matrix I I ℂ).toMonoidHom.comp S.ρ
  cont := S.cont.matrix_map Complex.continuous_conj
  unitary := fun g => by
    change (S.ρ g⁻¹).map (starRingEnd ℂ) = ((S.ρ g).map (starRingEnd ℂ))ᴴ
    rw [S.unitary]
    ext i j
    simp [Matrix.conjTranspose_apply]

theorem dual_trace (S : Colour G I) (g : G) : (dual S).trace g = S.trace g := by
  have a : ((dual S).ρ g).trace = star (S.ρ g).trace := by
    change ((S.ρ g).map (starRingEnd ℂ)).trace = _
    simp [Matrix.trace]
  rw [Colour.trace,Colour.trace,a]
  rfl

theorem dual_scalar {S : Colour G I} {g : G} {a : ℂ} (h : S.ρ g = a • 1) :
    (dual S).ρ g = star a • 1 := by
  change (S.ρ g).map (starRingEnd ℂ) = _
  rw [h]
  ext i j
  by_cases k : i = j <;> simp [k]

end

section
variable [Extra] {G N I J K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K] [DecidableEq K] [Nonempty K]
  {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {S : Colour G I} {S' : Colour G J} {U : Colour G K}
  (h : Limit R ν β P) (hb : 0 < β) (inj : Function.Injective R.ρ)
include h hb inj

/-- **Opposite charges have the same string tension.** -/
theorem _root_.Theory.WilsonVacuum.Limit.dual_tension
    (opp : ∀ z ∈ Subgroup.center G, ∃ a : ℂ, S.ρ z = a • 1 ∧ U.ρ z = star a • 1) :
    tension U P = tension S P := by
  have e : tension (dual S) P = tension S P := by
    have m (r T : ℕ) : mean (dual S) P r T = mean S P r T := by simp only [mean,dual_trace]
    simp only [tension,rate,m]
  rw [← e]
  exact h.centre_tension hb inj fun z hz => by
    obtain ⟨a,h1,h2⟩ := opp z hz
    exact ⟨star a,h2,dual_scalar h1⟩

variable (cl : Clusters P)
include cl

/-- **The string tension is subadditive on the characters of the centre.** -/
theorem _root_.Theory.WilsonVacuum.Limit.fuse_tension
    (add : ∀ z ∈ Subgroup.center G, ∃ a b : ℂ, S.ρ z = a • 1 ∧ S'.ρ z = b • 1 ∧
      U.ρ z = (a*b) • 1) : tension U P ≤ tension S P + tension S' P := by
  refine (h.centre_tension hb inj fun z hz => ?_).trans_le (h.split_tension hb inj cl)
  obtain ⟨a,b,h1,h2,h3⟩ := add z hz
  exact ⟨a*b,h3,tensor_scalar h1 h2⟩

variable (S) in
/-- The power S^⊗m and the bound for its string tension. -/
theorem _root_.Theory.WilsonVacuum.Limit.exists_power (m : ℕ) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (_ : Nonempty L) (V : Colour G L),
      (∀ (g : G) (a : ℂ), S.ρ g = a • 1 → V.ρ g = a^m • 1) ∧ tension V P ≤ m * tension S P := by
  induction m with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,inferInstance,plain,fun g a _ => ?_,?_⟩
    · rw [pow_zero,one_smul]
      rfl
    rw [h.centre_zero hb inj (S := plain) fun _ _ => rfl]
    simp
  | succ m ih =>
    obtain ⟨L,f,d,n,V,s,t⟩ := ih
    refine ⟨L × I,inferInstance,inferInstance,inferInstance,tensor V S,fun g a k => ?_,?_⟩
    · rw [pow_succ]
      exact tensor_scalar (s g a k) k
    refine (h.split_tension hb inj cl).trans ?_
    push_cast
    linarith only [t]

/-- **m strings of S carry every charge in which the centre acts by the m-th powers.** -/
theorem _root_.Theory.WilsonVacuum.Limit.power_tension (m : ℕ)
    (pow : ∀ z ∈ Subgroup.center G, ∃ a : ℂ, S.ρ z = a • 1 ∧ U.ρ z = a^m • 1) :
    tension U P ≤ m * tension S P := by
  obtain ⟨L,_,_,_,V,s,t⟩ := h.exists_power S hb inj cl m
  refine (h.centre_tension hb inj fun z hz => ?_).trans_le t
  obtain ⟨a,h1,h2⟩ := pow z hz
  exact ⟨a^m,h2,s z a h1⟩

end

/-! ## SU(n) -/

section
open Theory.SpecialColour
variable [Extra] {n : ℕ} [NeZero n] {β : ℝ} {P : Measure (Cell → SU n)}

/-- The representation S of SU(n) has the N-ality k: the central element exp(2πi/n) acts as
exp(2πi/n)^k. -/
def Nality {I : Type} [Fintype I] [DecidableEq I] (S : Colour (SU n) I) (k : ℕ) : Prop :=
  S.ρ (centre n) = Complex.exp (2*Real.pi*Complex.I/n)^k • 1

omit [Extra] in
theorem nality_defining : Nality (defining n) 1 := by
  rw [Nality,pow_one]
  rfl

omit [Extra] in
/-- The complex conjugate of the defining representation has the N-ality n-1. -/
theorem nality_dual : Nality (dual (defining n)) (n-1) := by
  have u := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  rw [Nality,dual_scalar nality_defining,pow_one]
  congr 1
  have s := u.norm'_eq_one (NeZero.ne n)
  have w : star (Complex.exp (2*Real.pi*Complex.I/n)) * Complex.exp (2*Real.pi*Complex.I/n) =
      1 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,s]
    simp
  have v : Complex.exp (2*Real.pi*Complex.I/n)^(n-1) * Complex.exp (2*Real.pi*Complex.I/n) =
      1 := by
    rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos n),u.pow_eq_one]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (w.trans v.symm)

variable {I J L : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  [Nonempty J] [Fintype L] [DecidableEq L] [Nonempty L] {S : Colour (SU n) I}
  {S' : Colour (SU n) J} {U : Colour (SU n) L} {k l : ℕ}
  (h : Limit (defining n) (haar n) β P) (hb : 0 < β)
include h hb

/-- **Representations of SU(n) with the same N-ality modulo n have the same string tension.** -/
theorem special_nality (a : Nality S k) (b : Nality S' l) (e : k ≡ l [MOD n]) :
    tension S P = tension S' P := by
  have u := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  refine special_tension h hb a (b.trans ?_)
  rw [← Nat.mod_add_div l n,← Nat.mod_add_div k n,e]
  simp only [pow_add,pow_mul,u.pow_eq_one,one_pow,mul_one]

/-- A charge of the defining representation and its opposite charge have the same tension. -/
theorem special_dual : tension (dual (defining n)) P = tension (defining n) P :=
  h.dual_tension hb defining_inj (S := defining n) (U := dual (defining n)) fun z hz => by
    obtain ⟨j,rfl⟩ := centre_powers hz
    refine ⟨Complex.exp (2*Real.pi*Complex.I/n)^j,?_,?_⟩
    · rw [map_pow,nality_defining,pow_one,smul_pow,one_pow]
    exact dual_scalar (by rw [map_pow,nality_defining,pow_one,smul_pow,one_pow])

variable (cl : Clusters P)
include cl

/-- **σ_(k+l) ≤ σ_k + σ_l for SU(n)**, at every β > 0 for which P clusters in the mean. -/
theorem special_fuse {m : ℕ} (a : Nality S k) (b : Nality S' l) (c : Nality U m)
    (e : m ≡ k+l [MOD n]) : tension U P ≤ tension S P + tension S' P :=
  (special_nality h hb c (S' := tensor S S') (l := k+l)
    (by rw [Nality,pow_add]; exact tensor_scalar a b) e).trans_le
      (h.split_tension hb defining_inj cl)

/-- N-ality m k needs at most m strings of N-ality k. -/
theorem special_power {m : ℕ} (a : Nality S k) (b : Nality S' l) (e : l ≡ m * k [MOD n]) :
    tension S' P ≤ m * tension S P := by
  obtain ⟨L,_,_,_,V,s,t⟩ := h.exists_power S hb defining_inj cl m
  refine (special_nality h hb b (S' := V) (l := m*k) ?_ e).trans_le t
  rw [Nality,Nat.mul_comm m k,pow_mul]
  exact s _ _ a

/-- **σ₁ ≤ m σ_k for SU(n) if m k ≡ 1 or m k ≡ -1 modulo n.** So the strings of an N-ality prime
to n are not much lighter than those of the defining representation. -/
theorem special_lower {m : ℕ} (a : Nality S k)
    (e : m * k ≡ 1 [MOD n] ∨ m * k ≡ n - 1 [MOD n]) :
    tension (defining n) P ≤ m * tension S P := by
  rcases e with e | e
  · exact special_power h hb cl a nality_defining e.symm
  exact (special_dual h hb).symm.trans_le (special_power h hb cl a nality_dual e.symm)

/-- **σ_k ≤ min(k,n-k) σ₁ for SU(n)**, at every β > 0 for which P clusters in the mean. -/
theorem special_min (hk : k ≤ n) (a : Nality S k) :
    tension S P ≤ (min k (n-k) : ℕ) * tension (defining n) P := by
  have p := special_power h hb cl (m := k) nality_defining a (by rw [mul_one])
  have q := special_power h hb cl (m := n-k) nality_dual a ?_
  · rw [special_dual h hb] at q
    rcases min_choice k (n-k) with e | e <;> rw [e]
    exacts [p,q]
  have n1 : 1 ≤ n := NeZero.pos n
  have e : (n-k)*(n-1) + n = k + n*(n-k) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' n1
    rw [Nat.add_sub_cancel_left,hi,Nat.add_sub_cancel]
    nlinarith only [hi]
  have f : (n-k)*(n-1) + n ≡ (n-k)*(n-1) [MOD n] := by simp [Nat.ModEq]
  have g : k + n*(n-k) ≡ k [MOD n] := by simp [Nat.ModEq]
  exact (g.symm.trans (e ▸ Nat.ModEq.refl _)).trans f

/-- **If n is prime, one unconfined charge frees all charges.** If some representation with N-ality
k ≢ 0 has string tension zero, then every representation with an N-ality has. -/
theorem special_prime (pr : n.Prime) (a : Nality S k) (ha : ¬ n ∣ k) (z : tension S P = 0)
    (b : Nality S' l) : tension S' P = 0 := by
  have c : Nat.Coprime k n := ((Nat.Prime.coprime_iff_not_dvd pr).mpr ha).symm
  obtain ⟨m,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime c pr.one_lt
  have e : l ≡ (l*m)*k [MOD n] := by
    have q : k*m ≡ 1 [MOD n] := by rw [Nat.ModEq,hm.2,Nat.mod_eq_of_lt pr.one_lt]
    have r := (q.mul_left l).symm
    rw [mul_one] at r
    rwa [mul_assoc,mul_comm m k]
  refine le_antisymm ((special_power h hb cl a b e).trans_eq ?_)
    (h.colour_nonneg hb defining_inj S')
  rw [z,mul_zero]

end

end
end Theory.WilsonScreening
