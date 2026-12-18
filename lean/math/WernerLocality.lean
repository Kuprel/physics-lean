import math.GrothendieckThree
import math.NoisyBell
import math.Measurement

/-!
# From the Born table to the order-three Grothendieck constant

A uniform shared bit removes the marginals from a local sign model.
Conversely, the signed sum of the four events recovers the correlations.
This treats every finite number of settings in one copy.
-/
namespace Theory.WernerLocality
noncomputable section
open Matrix NoisyBell Locc Qubit GrothendieckThree
open scoped Kronecker
variable {m n : ℕ}

/-- A common random index, independent of the settings, fixes both responses. -/
def Mixture {A B : Type} [DecidableEq A] [DecidableEq B] (P : Fin m → Fin n → A → B → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (a : ι → Fin m → A) (b : ι → Fin n → B),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ x y r s, P x y r s = ∑ i, if a i x = r ∧ b i y = s then w i else 0

/-- Our sign table is minus the usual correlator, matching the singlet sign. -/
def balanced (C : Table m n) (x : Fin m) (y : Fin n) (r s : Bool) : ℝ :=
  (1 - bit r * bit s * C x y) / 4

private theorem pair_count (a b r s : Bool) (w : ℝ) :
    (∑ t : Bool, if (if t then a else !a) = r ∧ (if t then !b else b) = s
      then w / 2 else 0) = w * ((1 - bit r * bit s * (bit a * bit b)) / 4) := by
  cases a <;> cases b <;> cases r <;> cases s <;> norm_num [bit] <;> ring

private theorem recover (a b : Bool) (w : ℝ) :
    (if a = true ∧ b = false then w else 0) + (if a = false ∧ b = true then w else 0)
    - (if a = true ∧ b = true then w else 0) - (if a = false ∧ b = false then w else 0)
    = w * (bit a * bit (!b)) := by
  cases a <;> cases b <;> simp [bit]

theorem mixture_iff (C : Table m n) : Mixture (balanced C) ↔ Local C := by
  constructor
  · rintro ⟨ι,_,w,a,b,hw,ht,h⟩
    let z := fun i => vertex (a i,fun y => !(b i y))
    refine mem_convexHull_of_exists_fintype w z hw ht (fun _ => Set.mem_range_self _) ?_
    funext x y
    have e : C x y = balanced C x y true false + balanced C x y false true
        - balanced C x y true true - balanced C x y false false := by
      simp [balanced,bit]
      ring
    rw [e,h,h,h,h,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib,Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (recover (a i x) (b i y) (w i)).symm
  · intro h
    obtain ⟨ι,_,w,z,hw,ht,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose p hp using hz
    refine ⟨ι × Bool,inferInstance,fun i => w i.1 / 2,
      fun i x => if i.2 then (p i.1).1 x else !((p i.1).1 x),
      fun i y => if i.2 then !((p i.1).2 y) else (p i.1).2 y,
      fun i => div_nonneg (hw _) (by norm_num),?_,?_⟩
    · rw [Fintype.sum_prod_type,← ht]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    · intro x y r s
      have eq : C x y = ∑ i, w i * (bit ((p i).1 x) * bit ((p i).2 y)) := by
        rw [← he]
        simp [Finset.sum_apply,← hp,vertex,product]
      rw [Fintype.sum_prod_type]
      simp_rw [pair_count]
      rw [balanced,eq]
      conv_lhs => lhs; lhs; rw [← ht]
      rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

def spin (u : Dir) (r : Bool) : Q :=
  ρ (bit r * u.val 0) (bit r * u.val 1) (bit r * u.val 2)

theorem spin_projective (u : Dir) : Measurement.Projective (spin u) := by
  have e : spin u = Measurement.binary (spin u true) := by
    funext b
    cases b
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [spin,bit,Measurement.binary,ρ_eq,one_apply] <;> ring
    · rfl
  rw [e]
  apply Measurement.binary_projective _ (ρ_isHermitian _ _ _)
  apply (ρ_pure_iff _ _ _).mpr
  simpa [bit,Fin.sum_univ_succ,add_assoc] using u.property

def born {A B : Type} (X : Pair) (P : Fin m → A → Q) (R : Fin n → B → Q)
    (x : Fin m) (y : Fin n) (r : A) (s : B) : ℝ :=
  (X * (P x r ⊗ₖ R y s)).trace.re

theorem joint (v : ℝ) (a : Fin m → Dir) (b : Fin n → Dir) :
    born (state v) (spin ∘ a) (spin ∘ b) = balanced (v • dots a b) := by
  funext x y r s
  simp only [born, Function.comp_apply, spin, state, add_mul, Matrix.smul_mul,
    Matrix.one_mul, trace_add, trace_smul, trace_kronecker, ρ_trace, singlet_corr,
    smul_eq_mul, balanced, Pi.smul_apply, dots, Fin.sum_univ_succ]
  simp [ρ_eq]
  ring

def SpinLocal (X : Pair) : Prop :=
  ∀ (m n : ℕ) (a : Fin m → Dir) (b : Fin n → Dir), Mixture (born X (spin ∘ a) (spin ∘ b))

theorem spin_threshold {v : ℝ} (hv : 0 ≤ v) : SpinLocal (state v) ↔ v ≤ 1 / K := by
  simp only [SpinLocal,joint,mixture_iff]
  exact threshold hv

end
end Theory.WernerLocality
