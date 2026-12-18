import math.HyperbolicComparison

/-!
# Domain of dependence in a normal neighborhood
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {u v f g : Vector ι} {A : Coeff ι}
  {c : Speed} {a : ℝ} {b : Event} {L : Set Event}

theorem Cut.zero (W : Cut c a b L) (ha : Smooth A) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hs : ∀ p ∈ L, CausalAt A c p) (he : ∀ p ∈ L, HomogeneousAt A u p)
    (h0 : ∀ p ∈ L, p.1 = a → ∀ i, u i p = 0) (i) : u i b = 0 := by
  obtain ⟨C,hc⟩ := W.estimate ha hu hs he
  have E := W.localized.mul (smooth_density hu)
  have hk := W.closed_region
  have pos (p) : 0 ≤ (W.weight * density u) p :=
    mul_nonneg (W.nonneg p) (density_nonneg u p)
  have hz : (∫ x : Space, (W.weight * density u) (a,x)) = 0 := by
    have hz' (x : Space) : (W.weight * density u) (a,x) = 0 := by
      rcases (W.nonneg (a,x)).eq_or_lt with l|l
      · exact mul_eq_zero_of_left l.symm _
      have e := h0 (a,x) (W.inside _ left_mem_uIcc l) rfl
      simp [density_at,e]
    simp_rw [hz']
    simp
  have h (t) (ht : t ∈ uIcc a b.1) :
      (b.1-a)*(∫ x : Space, production W.weight A u (t,x)) ≤
        C * ∫ x : Space, (W.weight * density u) (t,x) := by
    rw [← integral_const_mul,← integral_const_mul]
    exact integral_mono (((production_loc ha hu W.localized hk).integrable hk t).const_mul _)
      ((E.integrable hk t).const_mul _) (fun x => hc (t,x) ht)
  have allZero (t) (ht : t ∈ uIcc a b.1) :=
    E.zero_of_integral hk t (fun x => pos (t,x))
      (vanishing_integral (weighted_rate ha hu W.localized hk)
        (fun s => integral_nonneg fun x => pos (s,x)) hz h ht)
  suffices b ∈ {p | u i p = 0} from this
  refine closure_minimal ?_ (isClosed_eq (hu i).continuous continuous_const) W.vertex
  intro p hp
  exact zero_density ((mul_eq_zero.mp (allZero p.1 hp.1 p.2)).resolve_left hp.2.ne') i

def EvolvesAt (A : Coeff ι) (f u : Vector ι) (p : Event) :=
  ∀ i, dir T (u i) p = spatial A u i p + f i p

theorem spatial_sub (A : Coeff ι) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) :
    spatial A (u-v) = spatial A u - spatial A v := by
  have h (i) : ContDiff ℝ ∞ ((u-v) i) := (hu i).sub (hv i)
  exact eq_sub_of_add_eq (by rw [← spatial_add A h hv,sub_add_cancel])

/-- Differences in the forcing outside the cone need no bound. -/
theorem Cut.compare (W : Cut c a b L) (ha : Smooth A) (hs : ∀ p ∈ L, CausalAt A c p)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (he : ∀ p ∈ L, EvolvesAt A f u p) (hg : ∀ p ∈ L, EvolvesAt A g v p)
    (src : ∀ p ∈ L, ∀ i, f i p = g i p)
    (h0 : ∀ p ∈ L, p.1 = a → ∀ i, u i p = v i p) (i) : u i b = v i b := by
  have e : ∀ p ∈ L, HomogeneousAt A (u-v) p := by
    intro p hp j
    rw [Pi.sub_apply,dir_sub (hu j) (hv j),Pi.sub_apply,he p hp j,hg p hp j,
      src p hp j,spatial_sub A hu hv,Pi.sub_apply,Pi.sub_apply]
    abel
  exact sub_eq_zero.mp (W.zero ha (fun j => (hu j).sub (hv j)) hs e
    (fun p hp ht j => sub_eq_zero.mpr (h0 p hp ht j)) i)

end
end Theory.Hyperbolic
