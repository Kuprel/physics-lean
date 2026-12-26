import Mathlib
import math.Irreducible

/-!
# How many solid harmonics are there at degree ℓ?

Taylor coefficients are indexed by the x, y and z derivative counts.
In these coordinates the Laplacian simply sums three shifts. Its
vanishing determines every layer from the constant and linear layers
in z, which are arbitrary homogeneous polynomials in x and y.
-/
namespace Theory.AngularData
noncomputable section

abbrev Jet := ℕ → ℕ → ℕ → ℝ

def Homogeneous (l : ℕ) (a : Jet) := ∀ i j k, i+j+k ≠ l → a i j k = 0

def Harmonic (a : Jet) :=
  ∀ i j k, a (i+2) j k + a i (j+2) k + a i j (k+2) = 0

def space (l : ℕ) : Submodule ℝ Jet where
  carrier := {a | Homogeneous l a ∧ Harmonic a}
  zero_mem' := ⟨fun _ _ _ _ => rfl,by simp [Harmonic]⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    constructor
    · intro i j k h
      simp [ha i j k h,hb i j k h]
    · intro i j k
      simp only [Pi.add_apply]
      linarith [ha' i j k,hb' i j k]
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    constructor
    · intro i j k h
      simp [ha i j k h]
    · intro i j k
      simp only [Pi.smul_apply,← smul_add,ha' i j k,smul_zero]

abbrev Seed (l : ℕ) := (Fin (l+1) → ℝ) × (Fin l → ℝ)

variable {l : ℕ}

def build (l : ℕ) (s : Seed l) (i j : ℕ) : ℕ → ℝ
  | 0 => if h : i+j = l then s.1 ⟨i,by omega⟩ else 0
  | 1 => if h : i+j+1 = l then s.2 ⟨i,by omega⟩ else 0
  | k+2 => -(build l s (i+2) j k + build l s i (j+2) k)

theorem build_mem (s : Seed l) : build l s ∈ space l := by
  constructor
  · intro i j k
    induction k using Nat.twoStepInduction generalizing i j with
    | zero => intro h; rw [build,dite_eq_right (by omega)]
    | one => intro h; simp [build,h]
    | more k ih _ =>
      intro h
      rw [build,ih _ _ (by omega),ih _ _ (by omega)]
      simp
  · intro i j k
    rw [build,add_neg_cancel]

def data (l : ℕ) : space l →ₗ[ℝ] Seed l where
  toFun a := (fun i => a.val i (l-i) 0,fun i => a.val i (l-1-i) 1)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem recover (a : space l) : build l (data l a) = a.val := by
  funext i j k
  induction k using Nat.twoStepInduction generalizing i j with
  | zero =>
    rw [build]
    split_ifs with h
    · change a.val i (l-i) 0 = _
      rw [show l-i = j by omega]
    · exact (a.property.1 i j 0 (by omega)).symm
  | one =>
    rw [build]
    split_ifs with h
    · change a.val i (l-1-i) 1 = _
      rw [show l-1-i = j by omega]
    · exact (a.property.1 i j 1 h).symm
  | more k ih _ =>
    rw [build,ih,ih]
    linarith [a.property.2 i j k]

def equiv (l : ℕ) : space l ≃ₗ[ℝ] Seed l := LinearEquiv.ofBijective (data l) (by
  constructor
  · intro a b he
    exact Subtype.ext (by rw [← recover a,← recover b,he])
  · intro s
    refine ⟨⟨_,build_mem s⟩,Prod.ext ?_ ?_⟩
    · funext i
      change build l s i (l-i) 0 = s.1 i
      rw [build,dite_eq_left (by omega)]
    · funext i
      change build l s i (l-1-i) 1 = s.2 i
      rw [build,dite_eq_left (by omega)])

instance finite (l : ℕ) : FiniteDimensional ℝ (space l) :=
  (equiv l).symm.finiteDimensional

theorem angular_dimension (l : ℕ) : Module.finrank ℝ (space l) = 2*l+1 := by
  rw [(equiv l).finrank_eq]
  simp [Seed,Module.finrank_prod]
  omega

def basis (l : ℕ) : Module.Basis (Fin (2*l+1)) ℝ (space l) :=
  (Module.finBasis ℝ (space l)).reindex (finCongr (angular_dimension l))

end
end Theory.AngularData
