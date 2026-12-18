import math.HyperbolicFlux

/-!
# Controlling the lower-order energy production on a compact set
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {K : Set Event}

def Dominated (K : Set Event) (F : Vector ι → Scalar) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K → |F u p| ≤ C*density u p

variable {F G : Vector ι → Scalar}

theorem Dominated.sum {I : Type} (s : Finset I) {L : I → Vector ι → Scalar}
    (h : ∀ i, Dominated K (L i)) :
    Dominated K (fun u => ∑ i ∈ s, L i u) := by
  choose C c hc using h
  refine ⟨∑ i ∈ s, C i,Finset.sum_nonneg fun i _ => c i,fun u p hp => ?_⟩
  simp only [Finset.sum_apply,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hc i u p hp)

theorem Dominated.sub (hf : Dominated K F) (hg : Dominated K G) :
    Dominated K (fun u => F u - G u) := by
  obtain ⟨C,c,hc⟩ := hf
  obtain ⟨D,d,hd⟩ := hg
  refine ⟨C+D,add_nonneg c d,fun u p hp => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hc _ _ hp) (hd _ _ hp))

theorem Dominated.twice (hf : Dominated K F) : Dominated K (fun u => 2 • F u) := by
  obtain ⟨C,c,hc⟩ := hf
  refine ⟨C+C,by positivity,fun u p hp => ?_⟩
  simp only [two_smul,Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hc _ _ hp) (hc _ _ hp))

theorem quadratic_bound {Q : ι → ι → Scalar} (h : ∀ i j, ContDiff ℝ ∞ (Q i j))
    (hk : IsCompact K) : Dominated K (quad Q) := by
  have m (i j : ι) : Dominated K (fun u : Vector ι => Q i j * u i * u j) := by
    obtain ⟨C,hc⟩ := hk.exists_bound_of_continuousOn (h i j).continuous.continuousOn
    refine ⟨max C 0,le_max_right _ _,fun u p hp => ?_⟩
    simp only [Pi.mul_apply,abs_mul,mul_assoc]
    refine mul_le_mul ((show |Q i j p| ≤ C by simpa using hc p hp).trans (le_max_left _ _))
      ?_ (by positivity) (le_max_right _ _)
    nlinarith [sq_nonneg (|u i p|-|u j p|),sq_abs (u i p),sq_abs (u j p),
      point_component u p i,point_component u p j]
  exact Dominated.sum Finset.univ fun i => Dominated.sum Finset.univ (m i)

theorem remainder_bound (ha : Smooth A) (hk : IsCompact K) :
    Dominated K (remainder A) :=
  (quadratic_bound (ha none) hk).twice.sub (Dominated.sum Finset.univ fun k =>
    quadratic_bound (fun i j => smooth_dir (axis k) (ha (some k) i j)) hk)

end
end Theory.Hyperbolic
