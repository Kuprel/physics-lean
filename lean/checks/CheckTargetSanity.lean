import math.Exchange
import math.ZhangYeung

set_option autoImplicit false

/-!
# Small checks on the closed open-problem statements

These tests cover normalizations, witnesses and endpoint conventions.
They do not assert the open conclusions.
-/
namespace CheckTargetSanity
open Theory UnsolvedTargets Filter Set
open scoped Matrix Topology

-- U1. The identity is an allowed decoder at every size.
theorem identity_clifford (n : ℕ) : Magic.clifford (1 : ManyBitPauli.Register n) :=
  ⟨by simp, by simp, fun s => ⟨s, Or.inl (by simp)⟩⟩

-- U2. Any violation must be mixed.
theorem mixed {D : Fin 4 → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    [∀ i, DecidableEq (D i)] (ρ : Mat (RegisterEntropy.Config D))
    (h : ¬ zhangYeung (RegisterEntropy.profile 1 ρ)) :
    ¬ ∃ ψ, ρ = Universal.ketbra ψ ψ := by
  rintro ⟨ψ,rfl⟩
  exact h (ZhangYeung.pure 1 zero_le_one ψ)

-- U3. The diagonal block has the endpoint coefficient one half.
theorem werner_diagonal {d : ℕ} (i : Fin d) :
    wernerTest d (i,i) (i,i) = 1/2 := by
  norm_num [wernerTest, Matrix.one_apply]

-- U5. Adding a face boundary does not produce a syndrome.
theorem closed_boundary {L : ℕ} [NeZero L] (f : Toric.Checks L) :
    Toric.syndrome (Toric.boundary f) = 0 := by
  have cancel (a b c d : Fin 2) : a + b + (c + d) + (a + c) + (b + d) = 0 := by
    revert a b c d
    decide
  funext v
  simpa [Toric.syndrome, Toric.boundary] using
    cancel (f v) (f (v.1,v.2-1)) (f (v.1-1,v.2)) (f (v.1-1,v.2-1))

-- U6. Both endpoints belong to the specified window and lie in opposite phases.
theorem endpoints (h : kitaevSupersymmetry) :
    ∃ E F : ℕ → ℝ, ∃ e : ℝ, 0 < e ∧
      (∀ n, Kitaev.ground (n+3) 0 (E n)) ∧
      (∀ n, Kitaev.ground (n+3) (1/2) (F n)) ∧
      Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
      Tendsto (fun n => F n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,lo,hi,phase⟩ := h
  obtain ⟨E,e,he,lim,pos,_⟩ := phase 0 (by norm_num)
  obtain ⟨F,f,hf,lim',_,zero⟩ := phase (1/2) (by norm_num)
  rw [zero (by linarith)] at lim'
  exact ⟨E,F,e,pos (by linarith),he,hf,lim,lim'⟩

-- U9. Deterministic responses require only one hidden value.
theorem deterministic {X Y A B : ℕ} (f : Fin X → Fin A) (g : Fin Y → Fin B) :
    localTable (fun x y a b => if f x = a ∧ g y = b then 1 else 0) :=
  ⟨1,fun _ => 1,fun _ => f,fun _ => g,fun _ => zero_le_one,by simp,by simp⟩

-- U11. A repeated orbital has zero amplitude on the alternating subspace.
theorem exclusion {n : ℕ} {ψ : MooreRead.Word n → ℂ} (h : MooreRead.alternating ψ)
    (x : MooreRead.Word n) (i j : Fin n) (ne : i ≠ j) (eq : x i = x j) : ψ x = 0 :=
  Exchange.pauli_exclusion_many ψ (fun y a b hab => h a b hab y) x i j ne eq

-- U12. The particle-number constraint selects a nonempty sector on every torus.
theorem sector (n : ℕ) : Nonempty (Hubbard.Sector n) := by
  have count : 56 * (n+1)^2 ≤ (Finset.univ : Finset (Hubbard.Mode n)).card := by
    simp only [Finset.card_univ, Hubbard.Mode, Hubbard.Site, Hubbard.side,
      Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq count
  exact ⟨⟨s,hs⟩⟩

-- U15. The ten complex extents have unit sum before taking any limits.
theorem normalized {n : ℕ} [NeZero n] {ε : ℝ} {r : Fin 10 → ℂ} (h : IKKT.profile n ε r) :
    ∑ i, r i = 1 := by
  obtain ⟨_,_,_,nz,ratio⟩ := h
  simp_rw [ratio]
  rw [← Finset.sum_div, div_self nz]

end CheckTargetSanity
