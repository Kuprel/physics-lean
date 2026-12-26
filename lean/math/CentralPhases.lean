import Mathlib
import math.Irreducible

/-!
# Commutators of projective transformations

For an open surjection with central kernel, commutators of representatives
are independent of the representatives and vary continuously downstairs.
On commuting subgroups they form an alternating bicharacter. We work
directly with the quotient, without a continuous global phase choice.
-/
namespace Theory.CentralPhases

open Topology
open scoped commutatorElement
noncomputable section

structure Extension (U Q : Type*) [Group U] [Group Q]
    [TopologicalSpace U] [TopologicalSpace Q] where
  π : U →* Q
  onto : Function.Surjective π
  central : ∀ u, π u = 1 → ∀ v, v * u = u * v
  cont : Continuous π
  openMap : IsOpenMap π

variable {U Q : Type*} [Group U] [Group Q] [TopologicalSpace U] [TopologicalSpace Q]

def quotient [IsTopologicalGroup U] (Z : Subgroup U) [Z.Normal]
    (h : Z ≤ Subgroup.center U) : Extension U (U ⧸ Z) where
  π := QuotientGroup.mk' Z
  onto := QuotientGroup.mk_surjective
  central u hu := Subgroup.mem_center_iff.mp (h ((QuotientGroup.eq_one_iff u).mp hu))
  cont := QuotientGroup.continuous_mk
  openMap := QuotientGroup.isOpenMap_coe

namespace Extension

variable (D : Extension U Q)

def rep (x : Q) : U := (D.onto x).choose

@[simp] theorem project (x : Q) : D.π (D.rep x) = x := (D.onto x).choose_spec

def comm (x y : Q) : U := ⁅D.rep x, D.rep y⁆

theorem conj_eq {u v : U} (h : D.π u = D.π v) (a : U) :
    u * a * u⁻¹ = v * a * v⁻¹ := by
  have he := D.central (v⁻¹ * u) (by simp [h]) a
  calc
    _ = v * (v⁻¹ * u * a) * u⁻¹ := by group
    _ = _ := by rw [← he]; group

theorem comm_eq {u v : U} {x y : Q} (hx : D.π u = x) (hy : D.π v = y) :
    D.comm x y = ⁅u,v⁆ := by
  have aux (a b c : U) (h : D.π a = D.π b) : ⁅a,c⁆ = ⁅b,c⁆ := by
    rw [commutatorElement_def, commutatorElement_def, D.conj_eq h]
  unfold comm
  rw [aux (D.rep x) u _ ((D.project _).trans hx.symm)]
  apply inv_injective
  rw [commutatorElement_inv, commutatorElement_inv]
  exact aux _ _ _ ((D.project _).trans hy.symm)

@[simp] theorem comm_project (u v : U) : D.comm (D.π u) (D.π v) = ⁅u,v⁆ :=
  D.comm_eq rfl rfl

@[simp] theorem project_comm (x y : Q) : D.π (D.comm x y) = ⁅x,y⁆ := by
  simp [comm, commutatorElement_def]

theorem continuous_comm [IsTopologicalGroup U] :
    Continuous (fun p : Q × Q => D.comm p.1 p.2) := by
  have hm := (D.openMap.prodMap D.openMap).isQuotientMap
    (D.cont.prodMap D.cont) (D.onto.prodMap D.onto)
  rw [hm.continuous_iff]
  simp only [Function.comp_def, Prod.map, comm_project, commutatorElement_def]
  fun_prop

theorem conj_comm (u : U) (x y : Q) :
    u * D.comm x y * u⁻¹ =
      D.comm (D.π u * x * (D.π u)⁻¹) (D.π u * y * (D.π u)⁻¹) := by
  unfold comm
  rw [conjugate_commutatorElement]
  exact (D.comm_eq (u := u * D.rep x * u⁻¹) (v := u * D.rep y * u⁻¹)
    (by simp) (by simp)).symm

theorem invariant {x y : Q} (h : Commute x y) (s : Q) :
    D.comm (s*x*s⁻¹) (s*y*s⁻¹) = D.comm x y := by
  obtain ⟨u,rfl⟩ := D.onto s
  rw [← D.conj_comm]
  rw [D.central _ (by rw [D.project_comm, commutatorElement_eq_one_iff_mul_comm]; exact h) u]
  group

theorem flip (x y : Q) : (D.comm x y)⁻¹ = D.comm y x := commutatorElement_inv _ _

@[simp] theorem diag (x : Q) : D.comm x x = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr rfl

theorem mul_right (x y z : Q) (h : Commute x z) :
    D.comm x (y*z) = D.comm x y * D.comm x z := by
  rw [D.comm_eq (D.project x) (show D.π (D.rep y * D.rep z) = y*z by simp),
    commutatorElement_mul_right_eq_mul_conj]
  change D.comm x y * D.rep y * D.comm x z * (D.rep y)⁻¹ = _
  have hc : D.π (D.comm x z) = 1 := by
    rw [D.project_comm, commutatorElement_eq_one_iff_mul_comm]; exact h
  rw [mul_assoc (D.comm x y) (D.rep y) (D.comm x z), D.central _ hc (D.rep y)]
  group

theorem mul_left (x y z : Q) (h : Commute y z) :
    D.comm (x*y) z = D.comm y z * D.comm x z := by
  rw [← D.flip, D.mul_right _ _ _ h.symm, mul_inv_rev, D.flip, D.flip]

theorem comm_one (x : Q) : D.comm x 1 = 1 := by
  rw [D.comm_eq (D.project x) (map_one D.π)]
  simp [commutatorElement_def]

theorem power_right {x y : Q} (h : Commute x y) (n : ℕ) :
    D.comm x (y ^ n) = D.comm x y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, D.comm_one]
  | succ n ih => rw [pow_succ, D.mul_right _ _ _ h, ih, pow_succ]

theorem torsion {x y : Q} {n : ℕ} (h : Commute x y) (hx : x ^ n = 1) :
    D.comm x (y ^ n) = 1 := by
  rw [D.power_right h, ← D.flip, inv_pow, ← D.power_right h.symm, hx, D.comm_one, inv_one]

theorem cyclic (x : Q) (m : ℤ) (n : ℕ) : D.comm (x ^ m) (x ^ n) = 1 := by
  rw [D.comm_eq (show D.π (D.rep x ^ m) = x ^ m by simp)
    (show D.π (D.rep x ^ n) = x ^ n by simp)]
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (((Commute.refl (D.rep x)).zpow_left m).pow_right n).eq

omit [TopologicalSpace Q] in
theorem line_zpow (f : ℝ → Q) (add : ∀ s t, f (s+t) = f s * f t) (x : ℝ) (m : ℤ) :
    f (m * x) = f x ^ m := by
  have hz : f 0 = 1 := by
    apply mul_right_cancel (b := f 0)
    rw [← add, zero_add, one_mul]
  have hn (n : ℕ) : f (n * x) = f x ^ n := by
    induction n with
    | zero => simp [hz]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, add, ih, pow_succ]
  cases m with
  | ofNat n => simpa using hn n
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, zpow_negSucc]
    apply eq_inv_of_mul_eq_one_left
    rw [← hn, ← add]
    simpa using hz

omit [TopologicalSpace Q] in
theorem line_pow (f : ℝ → Q) (add : ∀ s t, f (s+t) = f s * f t) (x : ℝ) (n : ℕ) :
    f (n * x) = f x ^ n := by simpa using line_zpow f add x (n : ℤ)

variable [IsTopologicalGroup U] [T2Space U]

/-- A continuous one-parameter subgroup lifts to pairwise commuting
elements. For rational ratios they are powers of the same element. -/
theorem line (f : ℝ → Q) (hf : Continuous f) (add : ∀ s t, f (s+t) = f s * f t)
    (x y : ℝ) : D.comm (f x) (f y) = 1 := by
  have h (t : ℝ) : D.comm (f (t*y)) (f y) = 1 := by
    refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on t
      (isClosed_eq (D.continuous_comm.comp
        ((hf.comp (continuous_id.mul continuous_const)).prodMk continuous_const)) continuous_const) ?_
    intro q
    have hp : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have h1 : f (q * y) = f (y / q.den) ^ q.num := by
      rw [← line_zpow f add, Rat.cast_def]; congr 1; ring
    have h2 : f y = f (y / q.den) ^ q.den := by
      rw [← line_pow f add, mul_div_cancel₀ _ hp]
    exact (congrArg₂ D.comm h1 h2).trans (D.cyclic _ _ _)
  by_cases hy : y = 0
  · subst y
    rw [show f 0 = 1 by simpa using line_pow f add 0 0, D.comm_one]
  · simpa only [div_mul_cancel₀ _ hy] using h (x/y)

/-- A periodic one-parameter subgroup commutes upstairs with every
commuting one-parameter subgroup. Rational turns have finite order. -/
theorem circle (f g : ℝ → Q) (hf : Continuous f)
    (af : ∀ s t, f (s+t) = f s * f t) (ag : ∀ s t, g (s+t) = g s * g t)
    (hc : ∀ s t, Commute (f s) (g t)) (period : f 1 = 1) (x y : ℝ) :
    D.comm (f x) (g y) = 1 := by
  refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on x
    (isClosed_eq (D.continuous_comm.comp (hf.prodMk continuous_const)) continuous_const) ?_
  intro q
  have hp : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have ht : f (q : ℝ) ^ q.den = 1 := by
    rw [← line_pow f af, Rat.cast_def, mul_div_cancel₀ _ hp]
    simpa [period] using line_zpow f af 1 q.num
  have hy : g y = g (y / q.den) ^ q.den := by
    rw [← line_pow g ag, mul_div_cancel₀ _ hp]
  exact (congrArg (D.comm _) hy).trans (D.torsion (hc _ _) ht)

end Extension

end
end Theory.CentralPhases
