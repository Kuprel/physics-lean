import math.SmoothedLimitDyson
import math.EuclideanWordCutoffs

/-!
# Slice-word entries are iterated integrals of the separated table

The vacuum entry of a slice word is an iterated spatial integral of ordinary
separated table entries, weighted by the source. When the tables of a family of
systems converge entry by entry, dominated convergence carries the limit through
the integrals, because every table entry has modulus at most one.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary WightmanDomain SpatialSource MeasureTheory Filter Topology
open scoped InnerProductSpace

section
variable {Y H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Sample.letter_symm (M : Sample Y H) (a : Symbol Y) (x y : H) :
    ⟪M.letter a x, y⟫_ℂ = ⟪x, M.letter a y⟫_ℂ :=
  M.paired a x y

theorem Sample.table_append (M : Sample Y H) (pre v : List (Symbol Y)) :
    M.table (pre ++ v) = ⟪M.state pre.reverse, M.state v⟫_ℂ := by
  have e := CyclicDictionary.gram (Ω := M.Ω) M.paired pre.reverse v
  rw [List.reverse_reverse, List.map_id] at e
  exact e.symm

end

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]

/-- Integrate a function of separated words against the slices of a source. -/
def itab (J : Source X) : List (Option ℝ) → (List (Symbol X) → ℂ) → ℂ
  | [], g => g []
  | none :: w, g => itab J w (fun v => g (none :: v))
  | some u :: w, g => ∫ x, J.val (u, x) * itab J w (fun v => g (some x :: v))

/-- The same integral for a superposition of slice words. -/
def ptab (J : Source X) (p : Words (Option ℝ)) (s : Table X) : ℂ :=
  p.sum fun w c => c * itab J w s

variable [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] {J : Source X}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Sample
variable (M : Sample X E)

/-- A slice letter is the source-weighted integral of the separated letters. -/
theorem inner_sletter (hA : Continuous M.A) (u : ℝ) (φ y : E) :
    ⟪φ, M.sletter J (some u) y⟫_ℂ = ∫ x, J.val (u, x) * ⟪φ, M.letter (some x) y⟫_ℂ := by
  let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
    (innerSL ℂ φ).comp (M.T.comp (ContinuousLinearMap.apply ℂ E (M.T y)))
  have e := L.integral_comp_comm (smear_int J hA u)
  have l : ⟪φ, M.sletter J (some u) y⟫_ℂ = L (smear J M.A u) := rfl
  rw [l, smear, ← e]
  congr 1
  funext x
  simp [L, letter, innerSL_apply_apply]

/-- The vacuum-side test of a slice word, written through separated words. -/
theorem represent (hA : Continuous M.A) :
    ∀ (w : List (Option ℝ)) (φ : E), ⟪φ, M.sstate J w⟫_ℂ = itab J w (fun v => ⟪φ, M.state v⟫_ℂ)
  | [], _ => rfl
  | none :: w, φ => by
    change ⟪φ, M.T (M.sstate J w)⟫_ℂ = itab J w (fun v => ⟪φ, M.T (M.state v)⟫_ℂ)
    rw [← M.symmetric, represent hA w (M.T φ)]
    simp only [M.symmetric]
  | some u :: w, φ => by
    change ⟪φ, M.sletter J (some u) (M.sstate J w)⟫_ℂ =
      ∫ x, J.val (u, x) * itab J w (fun v => ⟪φ, M.letter (some x) (M.state v)⟫_ℂ)
    rw [M.inner_sletter hA]
    congr 1
    funext x
    rw [← M.letter_symm, represent hA w]
    simp only [M.letter_symm]

theorem itab_table (hA : Continuous M.A) (w : List (Option ℝ)) (pre : List (Symbol X)) :
    itab J w (fun v => M.table (pre ++ v)) = ⟪M.state pre.reverse, M.sstate J w⟫_ℂ := by
  rw [M.represent hA w]
  simp only [M.table_append]

theorem vacuum_packet (hA : Continuous M.A) (p : Words (Option ℝ)) :
    ⟪M.Ω, M.svector J p⟫_ℂ = ptab J p M.table := by
  rw [svector, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, ptab, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [inner_smul_right, M.represent hA w]
  rfl

end Sample

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- Entrywise convergence of tables gives convergence of every iterated slice integral. -/
theorem itab_tendsto (Q : ι → System X) {s : Table X}
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v) l (𝓝 (s v))) :
    ∀ (w : List (Option ℝ)) (pre : List (Symbol X)),
      Tendsto (fun k => itab J w (fun v => (Q k).M.table (pre ++ v))) l
        (𝓝 (itab J w (fun v => s (pre ++ v))))
  | [], pre => by simpa [itab] using h pre
  | none :: w, pre => by
    have t := itab_tendsto Q h w (pre ++ [none])
    simp only [List.append_assoc, List.singleton_append] at t
    exact t
  | some u :: w, pre => by
    have e (k : ι) (x : X) : itab J w (fun v => (Q k).M.table (pre ++ some x :: v)) =
        ⟪(Q k).M.state (some x :: pre.reverse), (Q k).M.sstate J w⟫_ℂ := by
      have t := (Q k).M.itab_table (J := J) (Q k).cont w (pre ++ [some x])
      simp only [List.append_assoc, List.singleton_append, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append] at t
      exact t
    show Tendsto (fun k => ∫ x, J.val (u, x) * itab J w (fun v => (Q k).M.table (pre ++ some x :: v)))
      l (𝓝 (∫ x, J.val (u, x) * itab J w (fun v => s (pre ++ some x :: v))))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖J.val (u, x)‖ * wordWeight J w) (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => ae_of_all _ fun x => ?_)
      (cost_int J (f := fun _ => wordWeight J w) continuous_const u) (ae_of_all _ fun x => ?_)
    · simp only [e]
      refine ((slice_cont J u).mul (Continuous.inner ?_ continuous_const)).aestronglyMeasurable
      show Continuous fun x => (Q k).M.T ((Q k).M.A x ((Q k).M.T ((Q k).M.state pre.reverse)))
      exact (Q k).M.T.continuous.comp ((Q k).cont.clm_apply continuous_const)
    · rw [e, norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      refine (mul_le_mul ((Q k).M.state_bound (some x :: pre.reverse))
        ((Q k).M.sstate_le J w) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    · have t := itab_tendsto Q h w (pre ++ [some x])
      simp only [List.append_assoc, List.singleton_append] at t
      exact t.const_mul _

theorem ptab_tendsto (Q : ι → System X) {s : Table X}
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v) l (𝓝 (s v))) (p : Words (Option ℝ)) :
    Tendsto (fun k => ptab J p (Q k).M.table) l (𝓝 (ptab J p s)) := by
  simp only [ptab, Finsupp.sum]
  refine tendsto_finsetSum _ fun w _ => (Tendsto.const_mul _ ?_)
  simpa using itab_tendsto (J := J) Q h w []

end
end Theory.EuclideanWord
