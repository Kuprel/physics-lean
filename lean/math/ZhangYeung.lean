import math.RegisterInformation
import math.UnsolvedTargets

/-!
# Four-register entropy and the Zhang–Yeung inequality

A possible violation requires a strict increase of a particular conditional
mutual information when the conditioning register changes. Complementary
entropy excludes this for pure states. A separate criterion uses monogamy
and applies to geometric entropy profiles.
-/

namespace Theory.ZhangYeung
open RegisterEntropy UnsolvedTargets
noncomputable section

abbrev Profile := Finset (Fin 4) → ℝ

def info (S : Profile) (a b : Fin 4) : ℝ := S {a} + S {b} - S {a,b}

def condInfo (S : Profile) (a b c : Fin 4) : ℝ :=
  S {a,c} + S {b,c} - S {c} - S {a,b,c}

def slack (S : Profile) : ℝ :=
  2 * condInfo S 0 1 2 + condInfo S 0 2 1 + condInfo S 1 2 0 +
    condInfo S 0 1 3 + info S 2 3 - info S 0 1

variable {S : Profile}

theorem criterion : zhangYeung S ↔ 0 ≤ slack S := sub_nonneg.symm

theorem cond_nonneg (h : Submodular S) {a b : Fin 4} (hab : a ≠ b) (c : Fin 4) :
    0 ≤ condInfo S a b c := by
  have p := h {a,c} {b,c}
  rw [show ({a,c} ∪ {b,c} : Finset (Fin 4)) = {a,b,c} by ext; simp; tauto,
    show ({a,c} ∩ {b,c} : Finset (Fin 4)) = {c} by ext; simp; grind] at p
  unfold condInfo
  linarith

theorem info_nonneg (h : Submodular S) (h₀ : 0 ≤ S ∅) {a b : Fin 4} (hab : a ≠ b) :
    0 ≤ info S a b := by
  have p := h {a} {b}
  rw [show ({a} ∪ {b} : Finset (Fin 4)) = {a,b} by ext; simp,
    show ({a} ∩ {b} : Finset (Fin 4)) = ∅ by ext; simp; grind] at p
  unfold info
  linarith

/-- The first four terms are nonnegative by strong subadditivity. The
last two compare the same pair of systems conditioned on B and on C. -/
theorem identity (S : Profile) :
    slack S = 2 * condInfo S 0 1 2 + condInfo S 0 2 1 + condInfo S 1 2 0 +
      condInfo S 2 3 0 + condInfo S 0 3 1 - condInfo S 0 3 2 := by
  unfold slack info condInfo
  rw [show ({2,0} : Finset (Fin 4)) = {0,2} by decide,
    show ({3,0} : Finset (Fin 4)) = {0,3} by decide,
    show ({3,1} : Finset (Fin 4)) = {1,3} by decide,
    show ({3,2} : Finset (Fin 4)) = {2,3} by decide,
    show ({0,2,3} : Finset (Fin 4)) = {2,0,3} by decide]
  ring

/-- A bound on the possible violation for mixed states. -/
theorem lower_bound (h : Submodular S) :
    condInfo S 0 3 1 - condInfo S 0 3 2 ≤ slack S := by
  rw [identity]
  linarith [cond_nonneg h (show (0 : Fin 4) ≠ 1 by decide) 2,
    cond_nonneg h (show (0 : Fin 4) ≠ 2 by decide) 1,
    cond_nonneg h (show (1 : Fin 4) ≠ 2 by decide) 0,
    cond_nonneg h (show (2 : Fin 4) ≠ 3 by decide) 0]

theorem of_complement (h : Submodular S) (symm : ∀ s, S s = S sᶜ) :
    zhangYeung S := by
  apply criterion.mpr
  refine le_trans ?_ (lower_bound h)
  unfold condInfo
  rw [symm {0,1}, symm {3,1}, symm {1}, symm {0,3,1},
    show ({0,1} : Finset (Fin 4))ᶜ = {3,2} by decide,
    show ({3,1} : Finset (Fin 4))ᶜ = {0,2} by decide,
    show ({1} : Finset (Fin 4))ᶜ = {0,3,2} by decide,
    show ({0,3,1} : Finset (Fin 4))ᶜ = {2} by decide]
  linarith

/-- U2 for pure states of four finite registers of arbitrary dimensions. -/
theorem pure {D : Fin 4 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Nonempty (D i)] (k : ℝ) (hk : 0 ≤ k) (ψ : Config D → ℂ) :
    zhangYeung (profile k (Universal.ketbra ψ ψ)) :=
  of_complement (profile_submodular k hk (Universal.ketbra_posSemidef ψ)) (pure_complement k ψ)

/-- Also covers mixed states with nonpositive tripartite information
on the first three registers. -/
theorem of_monogamy (h : Submodular S) (h₀ : 0 ≤ S ∅)
    (mono : info S 0 1 ≤ condInfo S 0 1 2) : zhangYeung S := by
  apply criterion.mpr
  unfold slack
  linarith [cond_nonneg h (show (0 : Fin 4) ≠ 1 by decide) 2,
    cond_nonneg h (show (0 : Fin 4) ≠ 2 by decide) 1,
    cond_nonneg h (show (1 : Fin 4) ≠ 2 by decide) 0,
    cond_nonneg h (show (0 : Fin 4) ≠ 1 by decide) 3,
    info_nonneg h h₀ (show (2 : Fin 4) ≠ 3 by decide)]

end
end Theory.ZhangYeung
