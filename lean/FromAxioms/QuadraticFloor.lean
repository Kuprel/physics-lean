import FromAxioms.BoostedEnergy

/-!
# A stable quadratic sector without a ground-state existence hypothesis

The quadratic coefficient of a realizable energy at large amplitude
cannot be negative on any ray. Realizations need only be asymptotic.
For a genuinely quadratic Hamiltonian the extra requirement is that
the scaled configurations are physical at arbitrarily large amplitude.
-/
namespace FromAxioms.QuadraticFloor
open Filter Topology FiniteGap VacuumCurvature
noncomputable section

variable {Generator : Type*} (spectrum : Generator → Set ℝ) (a22 : SourceNode.A22 spectrum)
  (g : Generator)

include a22 in
theorem leading {e : ℝ → ℝ} {c : ℝ}
    (physical : ∃ᶠ t in atTop, e t ∈ spectrum g)
    (limit : Tendsto (fun t => e t / t^2) atTop (𝓝 c)) : 0 ≤ c := by
  obtain ⟨b,hb⟩ := a22 g
  have h0 : Tendsto (fun t : ℝ => b/t^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  by_contra! hc
  obtain ⟨t,ht,hlt⟩ := (physical.and_eventually (limit.eventually_lt h0 hc)).exists
  exact hlt.not_ge (div_le_div_of_nonneg_right (hb ht) (sq_nonneg t))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (B : E →ₗ[ℝ] E) (symm : B.IsSymmetric)

/-- Different rays can have different subleading corrections. -/
def realizes := ∀ x, ∃ e : ℝ → ℝ,
  (∃ᶠ t in atTop, e t ∈ spectrum g) ∧
  Tendsto (fun t => e t / t^2) atTop (𝓝 (inner ℝ (B x) x / 2))

include a22 symm in
theorem stable (rays : realizes spectrum g B) : Stable B := by
  refine ⟨symm,fun x => ?_⟩
  obtain ⟨e,h,lim⟩ := rays x
  linarith [leading spectrum a22 g h lim]

include a22 symm in
theorem quadratic (bias : ℝ)
    (physical : ∀ x : E, ∃ᶠ t : ℝ in atTop,
      bias + inner ℝ (B (t • x)) (t • x) / 2 ∈ spectrum g) :
    Stable B := by
  apply stable spectrum a22 g B symm
  intro x
  refine ⟨_,physical x,?_⟩
  have h : Tendsto (fun t : ℝ => bias/t^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have lim := h.add_const (inner ℝ (B x) x / 2)
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  field_simp

variable [FiniteDimensional ℝ E]

include a22 symm in
theorem response (rays : realizes spectrum g B) :
    ∃ h : Stable B, Response B h :=
  ⟨stable spectrum a22 g B symm rays,VacuumCurvature.response _ _⟩

/-- A22 on unrelated generators is compatible with a negative energy
and even with arbitrarily negative lower bounds across generators. -/
theorem independent_bounds :
    SourceNode.A22 (fun g : ℝ => ({g} : Set ℝ)) ∧
      ¬ ∃ lo : ℝ, ∀ g : ℝ, ∀ e ∈ ({g} : Set ℝ), lo ≤ e := by
  refine ⟨fun _ => bddBelow_singleton,?_⟩
  rintro ⟨lo,h⟩
  linarith [h (lo-1) _ (Set.mem_singleton _)]

end
end FromAxioms.QuadraticFloor
