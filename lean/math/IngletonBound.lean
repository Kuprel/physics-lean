import math.RegisterPurification
import math.ZhangYeung

/-!
# A quantitative obstruction to violating four-party entropy inequalities

The Ingleton expression can be negative. Weak monotonicity bounds its
shortfall by the entropy of the entire state. Consequently a violation
of Zhang–Yeung would require enough entropy outside the four registers
to pay for three conditional mutual informations as well.
-/

namespace Theory.ZhangYeung
open RegisterEntropy UnsolvedTargets
open scoped ComplexOrder
noncomputable section

def ingleton (S : Profile) : ℝ :=
  condInfo S 0 1 2 + condInfo S 0 1 3 + info S 2 3 - info S 0 1

theorem slack_split (S : Profile) : slack S =
    ingleton S + condInfo S 0 1 2 + condInfo S 0 2 1 + condInfo S 1 2 0 := by
  unfold slack ingleton
  ring

variable {S : Profile}

/-- Weak monotonicity combined with four submodularity inequalities. -/
theorem ingleton_lower (h : Submodular S)
    (m : Monotone fun a => S a - S aᶜ) :
    S ∅ - S Finset.univ ≤ ingleton S := by
  have ha := m (show ({0} : Finset (Fin 4)) ⊆ {0,1} by decide)
  have hb := m (show ({1} : Finset (Fin 4)) ⊆ {0,1} by decide)
  have hc := m (show (∅ : Finset (Fin 4)) ⊆ {2} by decide)
  have hd := m (show (∅ : Finset (Fin 4)) ⊆ {3} by decide)
  have u := cond_nonneg h (show (0 : Fin 4) ≠ 1 by decide) 2
  have v := cond_nonneg h (show (0 : Fin 4) ≠ 1 by decide) 3
  have w := cond_nonneg h (show (2 : Fin 4) ≠ 3 by decide) 0
  have z := cond_nonneg h (show (2 : Fin 4) ≠ 3 by decide) 1
  simp only [show ({0} : Finset (Fin 4))ᶜ = {1,2,3} by decide,
    show ({1} : Finset (Fin 4))ᶜ = {0,2,3} by decide,
    show ({2} : Finset (Fin 4))ᶜ = {0,1,3} by decide,
    show ({3} : Finset (Fin 4))ᶜ = {0,1,2} by decide,
    show ({0,1} : Finset (Fin 4))ᶜ = {2,3} by decide, Finset.compl_empty] at ha hb hc hd
  simp only [ingleton, condInfo, info] at u v w z ⊢
  rw [show ({2,3,0} : Finset (Fin 4)) = {0,2,3} by decide,
      Finset.pair_comm 2 0, Finset.pair_comm 3 0] at w
  rw [show ({2,3,1} : Finset (Fin 4)) = {1,2,3} by decide,
      Finset.pair_comm 2 1, Finset.pair_comm 3 1] at z
  linarith only [ha,hb,hc,hd,u,v,w,z]

variable {D : Fin 4 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Nonempty (D i)] {ρ : State (Config D)}

/-- The most negative possible Ingleton value is bounded below by minus
the total entropy, in every local dimension. -/
theorem mixed_ingleton (k : ℝ) (hk : 0 ≤ k) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    -profile k ρ Finset.univ ≤ ingleton (profile k ρ) := by
  simpa only [profile_empty k ht, zero_sub] using
    ingleton_lower (profile_submodular k hk hp) (difference_monotone k hk hp ht)

theorem mixed_bound (k : ℝ) (hk : 0 ≤ k) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let S := profile k ρ
    condInfo S 0 1 2 + condInfo S 0 2 1 + condInfo S 1 2 0 - S Finset.univ ≤ slack S := by
  dsimp only
  rw [slack_split]
  linarith only [mixed_ingleton k hk hp ht]

/-- An explicit region of the mixed-state entropy cone satisfying U2. -/
theorem of_entropy_bound (k : ℝ) (hk : 0 ≤ k) (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (bound : let S := profile k ρ
             S Finset.univ ≤ condInfo S 0 1 2 + condInfo S 0 2 1 + condInfo S 1 2 0) :
    zhangYeung (profile k ρ) :=
  criterion.mpr ((sub_nonneg.mpr bound).trans (mixed_bound k hk hp ht))

end
end Theory.ZhangYeung
