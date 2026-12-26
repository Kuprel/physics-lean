import math.ModelOperations
import math.Evolution

/-!
# Recovering an evolution from its observable probabilities

The densities span all matrices over the complex numbers. Thus
continuity of readings implies continuity of the products of matrix
entries in which the arbitrary phase cancels. The same products
determine a unitary up to a phase.
-/

namespace Theory.TimeReadout
open Matrix KadisonWigner StateAutomorphisms StateEffects UnitaryActions ModelOperations
open ComplexConjugate Evolution
open scoped ComplexOrder
noncomputable section

variable {N : ℕ}
local notation "M" => Matrix (Fin N) (Fin N) ℂ

/-- A useful linearity argument for both tests and preparations. -/
theorem from_states (P : M → Prop) (zero : P 0) (add : ∀ A B, P A → P B → P (A+B))
    (scale : ∀ (z : ℂ) A, P A → P (z • A))
    (base : ∀ A ∈ densities (Fin N), P A) (A : M) : P A := by
  let S : Submodule ℂ M :=
    { carrier := {A | P A}
      add_mem' := add _ _
      zero_mem' := zero
      smul_mem' := scale }
  have herm (B : M) (hb : B.IsHermitian) : B ∈ S := by
    obtain ⟨v,p,hv,rfl⟩ := spectral hb
    exact S.sum_mem fun i _ => S.smul_of_tower_mem _ (show Universal.ketbra (v i) (v i) ∈ S from
      base _ (ketbra_mem (by simpa using hv i i)))
  rw [← realPart_add_I_smul_imaginaryPart A]
  exact add _ _ (herm _ (realPart A).property)
    (scale _ _ (herm _ (imaginaryPart A).property))

def Readings (U : ℝ → M) : Prop :=
  ∀ A ∈ densities (Fin N), ∀ E, Effect E →
    Continuous fun t => odds E (conjN (U t) A)

theorem matrix_coefficients {U : ℝ → M} (hu : ∀ t, (U t)ᴴ * U t = 1)
    (p : Readings U) (A E : M) :
    Continuous fun t => (E * conjN (U t) A).trace := by
  refine from_states (fun X => Continuous fun t => (E * conjN (U t) X).trace)
    (by simp; exact continuous_const) ?_ ?_ ?_ A
  · intro X Y hx hy
    simp only [map_add,Matrix.mul_add,trace_add]
    exact hx.add hy
  · intro z X hx
    simp only [conjN_apply,mul_smul_comm,smul_mul_assoc,trace_smul]
    exact (continuous_const (y := z)).smul hx
  intro X hX
  refine from_states (fun B => Continuous fun t => (B * conjN (U t) X).trace)
    (by simp; exact continuous_const) ?_ ?_ ?_ E
  · intro B C hb hc
    simp only [Matrix.add_mul,trace_add]
    exact hb.add hc
  · intro z B hb
    simp only [smul_mul_assoc,trace_smul]
    exact (continuous_const (y := z)).smul hb
  intro B hb
  have h := Complex.continuous_ofReal.comp (p X hX B ⟨hb.1,complement_density hb⟩)
  exact h.congr fun t => ManyBitPauli.trace_real hb.1.isHermitian (conj_mem (hu t) hX).1.isHermitian

theorem single_entry (U : M) (i j a b : Fin N) :
    conjN U (single j b 1) i a = U i j * conj (U a b) := by
  simp [conjN_apply,Matrix.mul_apply,single_apply,ite_and]

theorem products {U : ℝ → M} (hu : ∀ t, (U t)ᴴ * U t = 1)
    (p : Readings U) (i j a b : Fin N) :
    Continuous fun t => U t i j * conj (U t a b) := by
  simpa only [trace_single_mul,one_smul,single_entry] using
    matrix_coefficients hu p (single j b 1) (single a i 1)

theorem determine {U V : M} (e : ∀ A ∈ densities (Fin N), conjN U A = conjN V A)
    (A : M) : conjN U A = conjN V A := by
  refine from_states (fun X => conjN U X = conjN V X) (by simp) ?_ ?_ e A
  · intro X Y hx hy
    rw [map_add,map_add,hx,hy]
  · intro z X hx
    simp only [conjN_apply,mul_smul_comm,smul_mul_assoc] at hx ⊢
    rw [hx]

theorem phase {U V : M} (a : Fin N) (hv : Vᴴ * V = 1)
    (e : ∀ A ∈ densities (Fin N), conjN U A = conjN V A) : EqUpToPhase U V := by
  obtain ⟨b,hb⟩ : ∃ b, V a b ≠ 0 := by
    by_contra! h
    have d := congrArg (fun Z : M => Z a a) (mul_eq_one_comm.mp hv)
    simp [Matrix.mul_apply,h] at d
  have q (i j : Fin N) : U i j * conj (U a b) = V i j * conj (V a b) := by
    rw [← single_entry,← single_entry,determine e]
  have hn : ‖U a b‖ = ‖V a b‖ := by
    have t := congrArg norm (q a b)
    simp only [norm_mul,Complex.norm_conj,← sq] at t
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp t
  have hnz : conj (U a b) ≠ 0 := (map_ne_zero conj).mpr (norm_ne_zero_iff.mp
    (hn.symm ▸ norm_ne_zero_iff.mpr hb))
  refine ⟨conj (V a b) / conj (U a b),by
    rw [norm_div,Complex.norm_conj,Complex.norm_conj,hn,div_self (norm_ne_zero_iff.mpr hb)],?_⟩
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hnz,q,mul_comm]

theorem local_lift {U : ℝ → M} (a : Fin N) (hu : ∀ t, (U t)ᴴ * U t = 1)
    (p : Readings U) (e : ∀ A ∈ densities (Fin N), conjN (U 0) A = A) :
    ∃ d : ℝ, 0 < d ∧ ∃ W : ℝ → M, Continuous W ∧ W 0 = 1 ∧
      ∀ t ∈ Set.Icc 0 d, EqUpToPhase (W t) (U t) := by
  obtain ⟨z,hz,ez⟩ := phase (U := U 0) (V := 1) a (by simp)
    (fun X hx => (e X hx).trans (conjN_one X).symm)
  let f (t : ℝ) := ‖U t a a‖
  have f0 : f 0 = 1 := by simp [f,ez,hz]
  have c : Continuous f := by
    have h := (products hu p a a a a).norm.sqrt
    exact h.congr fun t => by rw [norm_mul,Complex.norm_conj,Real.sqrt_mul_self (norm_nonneg _)]
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0))
    (1/2) (by norm_num)
  let W (t : ℝ) : M := (conj (U t a a) / (max (f t) (1/2) : ℝ)) • U t
  refine ⟨d/2,by positivity,W,continuous_matrix fun i j => ?_,?_,?_⟩
  · have pos (t : ℝ) : 0 < max (f t) (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have r := (products hu p i j a a).div (Complex.continuous_ofReal.comp (c.max continuous_const))
      (fun t => Complex.ofReal_ne_zero.mpr (pos t).ne')
    exact r.congr fun t => by simp only [W,Matrix.smul_apply,smul_eq_mul,Pi.div_apply,Function.comp_apply]; ring
  · unfold W
    rw [f0,ez,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one,smul_smul]
    norm_num [show star z * z = 1 from star_mul_self_of_norm_eq_one hz,
      show conj z * z = 1 from star_mul_self_of_norm_eq_one hz]
  · intro t ht
    have near := h (x := t) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; linarith [ht.2])
    rw [f0,Real.dist_eq,abs_lt] at near
    have le : 1/2 ≤ f t := by linarith
    refine ⟨_,?_,rfl⟩
    rw [max_eq_left le,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < f t by linarith)]
    exact div_self (show f t ≠ 0 by linarith)

end
end Theory.TimeReadout
