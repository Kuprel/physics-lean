import math.JacobiEvolution
import math.HorizonCuts

/-!
# Rigidity of a parallel beam without a future caustic

For a symmetric tidal tensor with nonnegative trace, a parallel screen
stays nonsingular for all future time exactly when the tidal tensor
vanishes throughout the future. This includes trace-free curvature.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Raychaudhuri Matrix Set
open scoped Matrix.Norms.Operator

private theorem zero_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s t : ℝ} {d : E} (hd : HasDerivAt f d t) (ht : s ≤ t)
    (h : ∀ u, s ≤ u → f u = 0) : d = 0 := by
  have e : HasDerivWithinAt f 0 (Ici s) t :=
    (hasDerivWithinAt_const t (Ici s) (0:E)).congr h (h t ht)
  have u := uniqueDiffOn_Ici s t ht
  exact (hd.hasDerivWithinAt.derivWithin u).symm.trans (e.derivWithin u)

private theorem constant_future {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s t : ℝ} (d : ∀ u, s ≤ u → HasDerivAt f 0 u) (ht : s ≤ t) :
    f t = f s := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := s) (b := t)
    (f := f) (f' := fun _ => 0) (C := 0)
    (fun x hx => (d x hx.1).hasDerivWithinAt) (by simp) t (right_mem_Icc.mpr ht)
  simpa [sub_eq_zero] using h

theorem symmetric_zero {m : ℕ} {A : Screen m} (h : A.IsSymm)
    (ht : (A * A).trace = 0) : A = 0 := by
  have e : Aᴴ = A := by
    ext i k
    simpa using h.apply i k
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rwa [e]

variable {K : ℝ → Screen 2} (h : Continuous K) (hs : ∀ t, (K t).IsSymm)
  {s : ℝ} (tr : ∀ t, s ≤ t → 0 ≤ (K t).trace)

include h hs tr in
theorem no_caustic (reg : ∀ t, s ≤ t → (J K s (1,0) t).det ≠ 0) :
    ∀ t, s ≤ t → K t = 0 := by
  let X := J K s (1,0)
  let Y := V K s (1,0)
  let D := deformation X Y
  let θ := expansion X Y
  have dev (t) : Deviation X Y K t := deviation h s (1,0) t
  have tw t ht : (D t).IsSymm := no_twist h hs s t (reg t ht)
  have d (t) (ht : s ≤ t) :
      HasDerivAt θ (-(D t * D t).trace - (K t).trace) t :=
    raychaudhuri X Y K t (dev t) (reg t ht)
  have mono : AntitoneOn θ (Ici s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have a : s ≤ t := interior_subset ht
    rw [(d t a).deriv]
    exact sub_nonpos.mpr ((neg_nonpos.mpr (trace_sq_symm_nonneg _ (tw t a))).trans (tr t a))
  have start : θ s = 0 := by
    simp [θ,expansion,deformation,Y,(parallel_start h s).2]
  have flat (t) (ht : s ≤ t) : θ t = 0 := by
    refine le_antisymm ((mono (show s ∈ Ici s by simp) (show t ∈ Ici s by exact ht) ht).trans_eq start) ?_
    by_contra! neg
    obtain ⟨r,hr,hd⟩ := HorizonCuts.focus X Y K t neg
      (fun r _ => dev r) (fun r hr => tw r (ht.trans hr.1))
      (fun r hr => tr r (ht.trans hr.1))
    exact reg r (ht.trans hr.1) hd
  have dz (t) (ht : s ≤ t) : D t = 0 := by
    have e := zero_rate (d t ht) ht flat
    apply symmetric_zero (tw t ht)
    linarith [trace_sq_symm_nonneg _ (tw t ht),tr t ht]
  intro t ht
  have e := zero_rate (riccati_of_jacobi X Y K t (dev t) (reg t ht)) ht dz
  change -K t - D t * D t = 0 at e
  simpa [dz t ht] using e

include h in
theorem flat_future (z : ∀ t, s ≤ t → K t = 0) (t) (ht : s ≤ t) :
    J K s (1,0) t = 1 ∧ V K s (1,0) t = 0 := by
  have v (u) (hu : s ≤ u) : V K s (1,0) u = 0 := by
    refine Eq.trans ?_ (parallel_start h s).2
    exact constant_future (fun r hr => by simpa [z r hr] using! (deviation h s (1,0) r).law) hu
  refine ⟨?_,v t ht⟩
  refine Eq.trans ?_ (parallel_start h s).1
  exact constant_future (fun r hr => by simpa [v r hr] using! (deviation h s (1,0) r).velocity) ht

include h hs tr in
theorem caustic_iff :
    (∃ t, s < t ∧ (J K s (1,0) t).det = 0) ↔ ∃ u, s ≤ u ∧ K u ≠ 0 := by
  constructor
  · rintro ⟨t,ht,hd⟩
    by_contra! z
    rw [(flat_future h z t ht.le).1,det_one] at hd
    exact one_ne_zero hd
  · rintro ⟨u,hu,hk⟩
    by_contra! reg
    apply hk
    apply no_caustic h hs tr _ u hu
    intro t ht
    rcases ht.eq_or_lt with rfl|lt
    · rw [(parallel_start h s).1,det_one]
      exact one_ne_zero
    exact reg t lt

end
end Theory.JacobiEvolution
