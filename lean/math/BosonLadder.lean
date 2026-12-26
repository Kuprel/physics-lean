import math.BosonTotal

/-!
# The maximal raising and lowering graphs in occupation coordinates
-/
namespace Theory.FiniteBosons
open Complex DiagonalEnergy Filter
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def inc (i : ι) (n : Counts ι) := n + Pi.single i 1

theorem inc_self (i : ι) (n : Counts ι) : inc i n i = n i + 1 := by simp [inc]

theorem inc_injective (i : ι) : Function.Injective (inc i) := by
  intro n m h
  exact add_right_cancel h

theorem outside (i : ι) (n : Counts ι) : n ∉ Set.range (inc i) ↔ n i = 0 := by
  constructor
  · intro h
    by_contra hn
    apply h
    refine ⟨n - Pi.single i 1,?_⟩
    funext j
    by_cases he : j = i
    · subst j
      simp [inc]
      omega
    simp [inc,Pi.single_eq_of_ne he]
  · rintro h ⟨m,rfl⟩
    simp [inc_self] at h

def root (k : ℕ) : ℂ := ↑(Real.sqrt k)

theorem root_sq (k : ℕ) : root k * root k = k := by
  rw [root,← ofReal_mul,Real.mul_self_sqrt (by positivity),ofReal_natCast]

theorem root_real (k : ℕ) : conj (root k) = root k := conj_ofReal _

def up (i : ι) (x : Fock ι) : Counts ι → ℂ :=
  Function.extend (inc i) (fun n => root (n i + 1) * x n) 0

def down (i : ι) (x : Fock ι) (n : Counts ι) := root (n i + 1) * x (inc i n)

theorem up_inc (i : ι) (x : Fock ι) (n : Counts ι) :
    up i x (inc i n) = root (n i+1) * x n := (inc_injective i).extend_apply _ _ _

theorem up_zero (i : ι) (x : Fock ι) {n : Counts ι} (h : n ∉ Set.range (inc i)) :
    up i x n = 0 := Function.extend_apply' _ _ _ h

def Raises (i : ι) (x y : Fock ι) : Prop := ∀ n, y n = up i x n
def Lowers (i : ι) (x y : Fock ι) : Prop := ∀ n, y n = down i x n

theorem number {i : ι} {x y z : Fock ι} (hy : Lowers i x y) (hz : Raises i y z)
    (n : Counts ι) : z n = n i * x n := by
  rw [hz]
  by_cases hm : n ∈ Set.range (inc i)
  · obtain ⟨m,rfl⟩ := hm
    rw [up_inc,hy,down,← mul_assoc,root_sq,inc_self]
  rw [up_zero _ _ hm,(outside i n).mp hm,Nat.cast_zero,zero_mul]

variable [Fintype ι]

theorem mono_inc (z : ι → ℂ) (i : ι) (n : Counts ι) :
    mono z (inc i n) = mono z n * z i := by
  simp only [mono,inc,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem weight_inc (i : ι) (n : Counts ι) :
    weight (inc i n) * root (n i + 1) = weight n := by
  have e (j : ι) :
      (↑(Real.sqrt (inc i n j).factorial) : ℂ)⁻¹ * (if j = i then root (n i+1) else 1)
        = (↑(Real.sqrt (n j).factorial) : ℂ)⁻¹ := by
    by_cases hj : j = i
    · subst j
      rw [inc_self,ite_eq_left rfl,Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (by positivity),
        ofReal_mul,mul_inv_rev,root,mul_assoc,inv_mul_cancel₀ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))).ne'),mul_one]
    simp [inc,hj]
  have eq := Finset.prod_congr (s₁ := Finset.univ) rfl (fun j _ => e j)
  rw [Finset.prod_mul_distrib] at eq
  simpa [weight] using eq

end
end Theory.FiniteBosons
