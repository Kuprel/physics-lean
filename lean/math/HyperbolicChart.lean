import math.HyperbolicExtension

/-!
# Local existence and causal comparison with no global extension hypotheses
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {K U : Set Event}
  {f g u v : Vector ι} {c : Speed} {a : ℝ} {b p : Event}

theorem evolves_congr {B : Coeff ι} (h : AgreesAt A B p)
    (h0 : ∀ i, f i p = g i p) (h1 : ∀ i, u i =ᶠ[𝓝 p] v i)
    (he : EvolvesAt B g v p) : EvolvesAt A f u p := by
  intro i
  rw [spatial_congr h h1,h0 i,← he i,dir,dir,(h1 i).fderiv_eq]

theorem Cut.compareOn (W : Cut c a b K) (hk : IsCompact K) (ho : IsOpen U)
    (hs : K ⊆ U) (hb : b ∈ K) (ha : SmoothOn A U)
    (hc : ∀ p ∈ K, CausalAt A c p)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) U) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) U)
    (he : ∀ p ∈ K, EvolvesAt A f u p) (hd : ∀ p ∈ K, EvolvesAt A g v p)
    (src : ∀ p ∈ K, ∀ i, f i p = g i p)
    (h0 : ∀ p ∈ K, p.1 = a → ∀ i, u i p = v i p) (i) : u i b = v i b := by
  let χ := cutoff hk ho hs
  have sa : Smooth (truncate χ A) := fun l j k => (compact_coeff χ ho ha l j k).smooth
  rw [← (χ.germ (u i) hb).eq_of_nhds,← (χ.germ (v i) hb).eq_of_nhds]
  exact W.compare (u:=fun j => χ.w * u j) (v:=fun j => χ.w * v j)
    sa (fun p hp => causal_congr (truncate_agrees χ A hp) (hc p hp))
    (fun j => χ.extend ho (hu j)) (fun j => χ.extend ho (hv j))
    (fun p hp => evolves_congr (truncate_agrees χ A hp) (fun _ => rfl)
      (fun j => χ.germ (u j) hp) (he p hp))
    (fun p hp => evolves_congr (truncate_agrees χ A hp) (fun _ => rfl)
      (fun j => χ.germ (v j) hp) (hd p hp))
    src (fun p hp e j => by simp only [Pi.mul_apply,h0 p hp e j]) i

def base (K : Set Event) (a : ℝ) : Set Space := {x | (a,x) ∈ K}

theorem compact_base (hk : IsCompact K) (a) : IsCompact (base K a) := by
  have e : base K a = Prod.snd '' (K ∩ {p : Event | p.1 = a}) := by
    ext x
    constructor
    · exact fun h => ⟨(a,x),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨s,y⟩,⟨h,e⟩,rfl⟩
      change s = a at e
      subst s
      exact h
  rw [e]
  exact (hk.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem solveOn (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) (ha : SmoothOn A U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) {D : Set Space} {d : ι → Space → ℝ}
    (hd : IsOpen D) (ht : base K a ⊆ D) (hg : ∀ i, ContDiffOn ℝ ∞ (d i) D) :
    ∃ u, (∀ i, ContDiff ℝ ∞ (u i)) ∧
      (∀ x ∈ base K a, ∀ i, u i (a,x) = d i x) ∧ ∀ p ∈ K, EvolvesAt A f u p := by
  let χ := cutoff hk ho hs
  let ψ := cutoff (compact_base hk a) hd ht
  obtain ⟨v,hv,h0,he⟩ := existence (compact_coeff χ ho ha)
    (χ.compact.isCompact.image continuous_snd) (fun i => χ.extend ho (hf i)) a
    (fun i => ψ.extend hd (hg i))
  refine ⟨v,hv,fun x hx i => (h0 i x).trans (ψ.germ _ hx).eq_of_nhds,fun p hp => ?_⟩
  exact evolves_congr (A:=A) (B:=truncate χ A) (g:=fun j => χ.w * f j) (v:=v)
    (fun o i j => (truncate_agrees χ A hp o i j).symm)
    (fun _ => (χ.germ _ hp).eq_of_nhds.symm) (fun _ => EventuallyEq.rfl)
    (fun i => congrFun (he i) p)

end
end Theory.Hyperbolic
