import math.HyperbolicLowerOrder

/-!
# A shrinking weight inside a characteristic cone

Only the geometry of the weight is prescribed. The inequality on the
principal symbol is checked separately for each evolution system.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

abbrev Speed := Event → Space → ℝ

def spatialGradient (w : Scalar) (p : Event) : Space :=
  fun k => dir (axis k) w p

/-- The positive part stays inside L. Either direction of time is allowed.
The vertex can be on the zero set of the weight. -/
structure Cut (c : Speed) (a : ℝ) (b : Event) (L : Set Event) where
  weight : Scalar
  smooth : ContDiff ℝ ∞ weight
  compact : HasCompactSupport weight
  nonneg : ∀ p, 0 ≤ weight p
  inside : ∀ p, p.1 ∈ uIcc a b.1 → 0 < weight p → p ∈ L
  tilt : ∀ p, p.1 ∈ uIcc a b.1 → 0 < weight p →
    (b.1-a)*dir T weight p + |b.1-a| * c p (spatialGradient weight p) ≤ 0
  vertex : b ∈ closure {p : Event | p.1 ∈ uIcc a b.1 ∧ 0 < weight p}

variable {ι : Type} [Fintype ι] {A : Coeff ι} {u : Vector ι}
  {c : Speed} {a : ℝ} {b : Event} {L : Set Event} {p : Event}

def symbol (A : Coeff ι) (p : Event) (v : ι → ℝ) (ξ : Space) :=
  ∑ k, ξ k * ∑ i, ∑ j, A.entry (some k) i j p * v i * v j

def CausalAt (A : Coeff ι) (c : Speed) (p : Event) :=
  ∀ v ξ, |symbol A p v ξ| ≤ c p ξ * ∑ i, (v i)^2

def boundary (w : Scalar) (A : Coeff ι) (u : Vector ι) (p : Event) :=
  dir T w p * density u p - ∑ k, dir (axis k) w p * flux A u k p

def production (w : Scalar) (A : Coeff ι) (u : Vector ι) : Scalar :=
  dir T (w * density u) - ∑ k, dir (axis k) (w * flux A u k)

theorem product_balance {w : Scalar} (hw : ContDiff ℝ ∞ w) (ha : Smooth A)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (p) :
    production w A u p = boundary w A u p +
      w p * (dir T (density u) p - ∑ k, dir (axis k) (flux A u k) p) := by
  simp only [production,Pi.sub_apply,Finset.sum_apply,boundary,
    dir_product hw (smooth_density hu),dir_product hw (smooth_flux ha hu _),
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

namespace Cut
variable (W : Cut c a b L)

def region := Prod.snd '' tsupport W.weight

theorem closed_region : IsCompact W.region :=
  W.compact.isCompact.image continuous_snd

theorem localized : Localized W.region W.weight :=
  ⟨W.smooth,fun p hp => by
    by_contra h
    exact hp ⟨p,subset_tsupport W.weight h,rfl⟩⟩

theorem zero_gradient (hp : W.weight p = 0) (d) : dir d W.weight p = 0 := by
  have m : IsLocalMin W.weight p :=
    Eventually.of_forall fun q => hp.le.trans (W.nonneg q)
  rw [dir,m.fderiv_eq_zero]
  rfl

theorem dissipative (ht : p.1 ∈ uIcc a b.1) (hp : 0 < W.weight p) (u : Vector ι)
    (hs : CausalAt A c p) :
    (b.1-a) * boundary W.weight A u p ≤ 0 := by
  have h := hs (fun i => u i p) (spatialGradient W.weight p)
  rw [← density_at] at h
  have e : (∑ k, dir (axis k) W.weight p * flux A u k p) =
      symbol A p (fun i => u i p) (spatialGradient W.weight p) := by
    simp only [symbol,spatialGradient,flux,quad,Finset.sum_apply,Pi.mul_apply]
  rw [boundary,e,mul_sub]
  apply sub_nonpos.mpr
  have m := mul_nonpos_of_nonpos_of_nonneg (W.tilt p ht hp) (density_nonneg u p)
  have z := mul_le_mul_of_nonneg_left h (abs_nonneg (b.1-a))
  rw [← abs_mul] at z
  linarith only [m,z,neg_le_abs ((b.1-a) *
    symbol A p (fun i => u i p) (spatialGradient W.weight p))]

end Cut

theorem Cut.estimate (W : Cut c a b L) (ha : Smooth A)
    (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hs : ∀ p ∈ L, CausalAt A c p) (he : ∀ p ∈ L, HomogeneousAt A u p) :
    ∃ C : ℝ, ∀ p : Event, p.1 ∈ uIcc a b.1 →
      (b.1-a)*production W.weight A u p ≤ C * (W.weight * density u) p := by
  obtain ⟨C,_,h⟩ := remainder_bound ha W.compact.isCompact
  refine ⟨|b.1-a| * C,fun p ht => ?_⟩
  rw [product_balance W.smooth ha hu,Pi.mul_apply]
  rcases (W.nonneg p).eq_or_lt with hp|hp
  · simp [boundary,W.zero_gradient hp.symm,hp.symm]
  have hx := W.inside p ht hp
  rw [homogeneous_balance ha hu (he p hx),mul_add]
  refine (add_le_of_nonpos_left (W.dissipative ht hp u (hs p hx))).trans ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hp]
  calc
    _ ≤ |b.1-a| * (W.weight p * (C * density u p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h u p (subset_tsupport _ hp.ne')) hp.le) (abs_nonneg _)
    _ = _ := by ring

end
end Theory.Hyperbolic
