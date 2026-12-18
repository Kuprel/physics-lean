import math.RegisterInformation

/-!
# Entropy profiles with a purifying reference

Add one register while retaining the full marginal entropy table of
the original state. This turns weak monotonicity into submodularity.
-/
namespace Theory.RegisterEntropy
open Matrix Composite Shannon Entanglement Universal Block
open scoped ComplexOrder
noncomputable section

variable {ι : Type} {D : ι → Type} {E : Type}

def extend (D : ι → Type) (E : Type) : Option ι → Type
  | none => E
  | some i => D i

def unpack (D : ι → Type) (E : Type) : Config (extend D E) ≃ Config D × E where
  toFun x := (fun i => x (some i), x none)
  invFun p i := match i with
    | none => p.2
    | some j => p.1 j
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

def lift (s : Finset ι) : Finset (Option ι) := s.map ⟨some,Option.some_injective _⟩

@[simp] theorem some_lift {s : Finset ι} {i : ι} : some i ∈ lift s ↔ i ∈ s := by
  simp [lift]

@[simp] theorem none_lift {s : Finset ι} : none ∉ lift s := by
  simp [lift]

def retained (E : Type) [Nonempty E] {s : Finset ι} {A : Type}
    (b : Block D s A) : Block (extend D E) (lift s) A where
  read x := b.read (unpack D E x).1
  onto a := by
    obtain ⟨x,rfl⟩ := b.onto a
    exact ⟨(unpack D E).symm (x,Classical.arbitrary E),rfl⟩
  agree x y := by
    rw [b.agree]
    constructor
    · intro h i
      cases i with
      | none => simp
      | some j => exact fun hj => h j (some_lift.mp hj)
    · exact fun h i hi => h (some i) (some_lift.mpr hi)

def withReference (E : Type) [DecidableEq ι] {s : Finset ι} {A : Type}
    (b : Block D s A) : Block (extend D E) (insert none (lift s)) (A × E) where
  read x := (b.read (unpack D E x).1, (unpack D E x).2)
  onto := by
    rintro ⟨a,e⟩
    obtain ⟨x,rfl⟩ := b.onto a
    exact ⟨(unpack D E).symm (x,e),rfl⟩
  agree x y := by
    rw [Prod.mk.injEq, b.agree]
    constructor
    · rintro ⟨h,h'⟩ i
      cases i with
      | none => exact fun _ => h'
      | some j => exact fun hj => h j (by simpa using hj)
    · exact fun h => ⟨fun i hi => h (some i) (by simpa using hi),h none (by simp)⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    [∀ i, DecidableEq (D i)] {ρ : State (Config D)}

/-- A common pure extension preserves all of the marginal entropies at once. -/
theorem pure_extension (k : ℝ) (hk : 0 ≤ k) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ P : Finset (Option ι) → ℝ, Submodular P ∧ (∀ s, P s = P sᶜ) ∧
      ∀ a, P (lift a) = profile k ρ a := by
  obtain ⟨ψ,_,red⟩ := purification hp ht
  let R := Config D
  let D' := extend D R
  let _ : ∀ i, Fintype (D' i) := by
    intro i; cases i <;> simp only [D', extend, R, Config] <;> infer_instance
  let _ : ∀ i, Nonempty (D' i) := by
    intro i; cases i <;> simp only [D', extend, R, Config] <;> infer_instance
  let _ : ∀ i, DecidableEq (D' i) := by
    intro i; cases i <;> simp only [D', extend, R, Config] <;> infer_instance
  let φ : Config D' → ℂ := ψ ∘ unpack D R
  have pos := ketbra_posSemidef φ
  refine ⟨profile k (ketbra φ φ),profile_submodular k hk pos,pure_complement k φ,?_⟩
  intro s
  let e := partition D s
  rw [profile_at k pos (retained R (select D s)) (withReference R (select D sᶜ))
    (by rw [Finset.disjoint_left]; intro i; cases i <;> simp)
    (by ext i; cases i <;> simp; tauto)
    (fun q => (unpack D R).symm (e.symm (q.1,q.2.1),q.2.2)) (by
      intro x
      change (unpack D R).symm (e.symm (e (unpack D R x).1),(unpack D R x).2) = x
      rw [e.symm_apply_apply,Prod.mk.eta,Equiv.symm_apply_apply])]
  rw [← red]
  unfold profile reduced
  congr 1
  ext i j
  simp only [ptraceB_apply, submatrix_apply, ketbra_apply, Fintype.sum_prod_type,
    φ, Function.comp_apply, Equiv.apply_symm_apply, e]
  rfl

/-- Enlarging a subsystem can only increase its entropy relative to
the entropy of its complement. This is weak monotonicity. -/
theorem difference_monotone (k : ℝ) (hk : 0 ≤ k) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    Monotone (fun a => profile k ρ a - profile k ρ aᶜ) := by
  obtain ⟨P,hP,comp,same⟩ := pure_extension k hk hp ht
  intro a b ab
  have h := hP (lift b) (lift aᶜ)ᶜ
  have hu : lift b ∪ (lift aᶜ)ᶜ = (lift bᶜ)ᶜ := by
    ext i
    cases i with
    | none => simp
    | some j => simp [or_iff_left_of_imp (show j ∈ a → j ∈ b from fun hj => ab hj)]
  have hi : lift b ∩ (lift aᶜ)ᶜ = lift a := by
    ext i
    cases i with
    | none => simp
    | some j => simp [and_iff_right_of_imp (show j ∈ a → j ∈ b from fun hj => ab hj)]
  rw [hu,hi,← comp,← comp,same,same,same,same] at h
  dsimp
  linarith

end
end Theory.RegisterEntropy
