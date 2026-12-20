import math.HolographyBenchmarks

/-!
# The connected four-point coefficient at finite colour rank

Two incoming pairs can hit the two outgoing pairs in six ways after
the legs at each destination are forgotten. Four bijections realize
each pattern. The two unsplit patterns have two independent colour
choices. The other four have only one free colour.
-/
namespace Theory.SingletFour
noncomputable section
set_option autoImplicit false
open UnsolvedTargets SingletProbe

private theorem decompose (n : ℕ) (f : Equiv.Perm (Fin (n+1)) → ℂ) :
    ∑ σ, f σ = ∑ i : Fin (n+1), ∑ p : Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm (i,p)) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]

private theorem split3 (f : Equiv.Perm (Fin 3) → ℂ) :
    ∑ σ, f σ = (∑ p, f (Equiv.Perm.decomposeFin.symm (0,p))) +
      (∑ p, f (Equiv.Perm.decomposeFin.symm (1,p))) +
      (∑ p, f (Equiv.Perm.decomposeFin.symm (2,p))) := by
  rw [decompose 2, Fin.sum_univ_three]

private theorem split2 (f : Equiv.Perm (Fin 2) → ℂ) :
    ∑ σ, f σ = f (Equiv.Perm.decomposeFin.symm (0,1)) +
      f (Equiv.Perm.decomposeFin.symm (1,1)) := by
  rw [decompose 1, Fin.sum_univ_two]
  simp only [Fintype.sum_unique]
  rfl

set_option maxHeartbeats 1200000 in
theorem patterns (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    ∑ σ : Equiv.Perm (Fin 4), f (slot (σ 0)) (slot (σ 1)) (slot (σ 2)) (slot (σ 3)) =
      4*(f 0 0 1 1 + f 1 1 0 0 + f 0 1 0 1 + f 1 0 0 1 + f 0 1 1 0 + f 1 0 1 0) := by
  rw [decompose 3, Fin.sum_univ_four]
  simp only [split3, split2]
  change ((f 0 0 1 1 + f 0 0 1 1) + (f 0 1 0 1 + f 0 1 1 0) + (f 0 1 1 0 + f 0 1 0 1)) +
    ((f 0 0 1 1 + f 0 0 1 1) + (f 0 1 0 1 + f 0 1 1 0) + (f 0 1 1 0 + f 0 1 0 1)) +
    ((f 1 0 0 1 + f 1 0 1 0) + (f 1 0 0 1 + f 1 0 1 0) + (f 1 1 0 0 + f 1 1 0 0)) +
    ((f 1 0 1 0 + f 1 0 0 1) + (f 1 1 0 0 + f 1 1 0 0) + (f 1 0 1 0 + f 1 0 0 1)) = _
  ring

def leg {D : ℕ} (G : Propagator) (a c e : Fin D) (i j : Fin 2) : ℂ :=
  if a = ![c,e] j then G i j else 0

def term (D : ℕ) (G : Propagator) (i j k l : Fin 2) :=
  ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    leg G a c e 0 i * leg G a c e 0 j * leg G b c e 1 k * leg G b c e 1 l

theorem left (D : ℕ) (G : Propagator) (i j k l : Fin 2) :
    term D G i j k l = term D G j i k l := by
  unfold term
  simp_rw [mul_comm (leg G _ _ _ 0 i) (leg G _ _ _ 0 j)]

theorem right (D : ℕ) (G : Propagator) (i j k l : Fin 2) :
    term D G i j k l = term D G i j l k := by
  unfold term
  simp_rw [mul_right_comm _ (leg G _ _ _ 1 k) (leg G _ _ _ 1 l)]

theorem direct (D : ℕ) (G : Propagator) :
    term D G 0 0 1 1 = (D:ℂ)^2 * (G 0 0 * G 1 1)^2 := by
  have h (a b c e : Fin D) :
      leg G a c e 0 0 * leg G a c e 0 0 * leg G b c e 1 1 * leg G b c e 1 1 =
        if b = e then (if a = c then (G 0 0 * G 1 1)^2 else 0) else 0 := by
    by_cases i : a = c <;> by_cases j : b = e <;> simp [leg,i,j]
    ring
  simp [term,h]
  ring

theorem exchanged (D : ℕ) (G : Propagator) :
    term D G 1 1 0 0 = (D:ℂ)^2 * (G 0 1 * G 1 0)^2 := by
  have h (a b c e : Fin D) :
      leg G a c e 0 1 * leg G a c e 0 1 * leg G b c e 1 0 * leg G b c e 1 0 =
        if a = e then (if b = c then (G 0 1 * G 1 0)^2 else 0) else 0 := by
    by_cases i : a = e <;> by_cases j : b = c <;> simp [leg,i,j]
    ring
  simp [term,h]
  ring

theorem mixed (D : ℕ) (G : Propagator) :
    term D G 0 1 0 1 = (D:ℂ) * cross G := by
  have h (a b c e : Fin D) :
      leg G a c e 0 0 * leg G a c e 0 1 * leg G b c e 1 0 * leg G b c e 1 1 =
        if a = b then (if a = c then (if a = e then cross G else 0) else 0) else 0 := by
    simp only [leg,Matrix.cons_val_zero,Matrix.cons_val_one, Matrix.cons_val_fin_one]
    unfold cross
    grind
  simp [term,h]

theorem reduce (D : ℕ) (G : Propagator) :
    wick D G = (4*((D:ℂ)^2 * free G + 4*D*cross G)) / (2*(D:ℂ))^2 := by
  unfold wick
  simp only [Fin.prod_univ_four]
  change (∑ σ : Equiv.Perm (Fin 4), term D G (slot (σ 0)) (slot (σ 1))
    (slot (σ 2)) (slot (σ 3))) / _ = _
  rw [patterns, direct, exchanged, left D G 1 0, left D G 1 0, right D G 0 1 1 0,
    mixed, free]
  ring

theorem coefficient {D : ℕ} (h : 0 < D) (G : Propagator) :
    wick D G - free G = 4/(D:ℂ)*cross G := by
  have n : (D:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [reduce]
  field_simp
  ring

theorem solution : UnsolvedTargets.singletFourPoint := by
  intro N h G
  dsimp only
  have hp : 0 < N^2-1 := by
    have : 4 ≤ N^2 := by nlinarith
    omega
  have e := coefficient hp G
  refine ⟨e,?_⟩
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right (div_ne_zero (by norm_num)
    (by exact_mod_cast hp.ne'))]

end
end Theory.SingletFour
