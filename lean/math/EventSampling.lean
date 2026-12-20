import math.EventGaussianRank

/-!
# Why complete continuum data are a substantive assumption

Every finite table has a Gaussian realization of its contrast. Even a
countable collection of event labels cannot by itself fill a neighborhood
in a positive dimensional smooth chart.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set

variable {E : Type*} {D : Table E} {p : E}

theorem finite_rank [Finite E] (D : Table E) : FiniteRank D := by
  let _ := Fintype.ofFinite E
  exact FiniteDimensional.span_of_finite ℝ (finite_range (column D))

theorem finite_realization [Finite E] (P : Table E) :
    ∃ Q : Table E, Born Q ∧ Valid Q ∧ contrast Q = contrast P :=
  Gaussian.realization (balanced P) (finite_rank _)

theorem uncountable_readings {n : ℕ} (i : Fin n) (C : Patch D p (Readings n)) :
    ¬ Countable E := by
  intro _
  let x := C.read p
  have u : range C.read ∈ 𝓝 x := by rw [show x = C.read p from rfl,← C.read_nhds]; exact range_mem_map
  have h : Function.Surjective (fun z : E × ℕ => (C.read z.1 i - x i) * z.2) := by
    intro r
    have t : Tendsto (fun k : ℕ => x + fun _ => r / k) atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro j
      simpa only [add_zero] using! (tendsto_const_nhds (x := x j)).add
        (tendsto_const_div_atTop_nhds_zero_nat r)
    obtain ⟨k,⟨e,he⟩,hk⟩ := ((t.eventually u).and (eventually_gt_atTop 0)).exists
    refine ⟨(e,k),?_⟩
    have ne : (k : ℝ) ≠ 0 := by positivity
    simp only [he,Pi.add_apply,add_sub_cancel_left,div_mul_cancel₀ _ ne]
  exact (not_countable (α := ℝ)) h.countable

theorem no_countable_atlas [Countable E] {n : ℕ} (h : 0 < n) : ¬ Local D p n := by
  intro a
  obtain ⟨C⟩ := a.patch
  exact uncountable_readings ⟨0,h⟩ C inferInstance

end
end Theory.EventGeometry
