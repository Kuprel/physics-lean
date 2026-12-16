import FromAxioms.LinearContinuation
import FromAxioms.Rays

/-!
# Extending a null pencil along a specified generator

Once the position and velocity of a geodesic are given, the remaining
three frame vectors, both separations and their rates form a linear
system. Keeping the full vectors avoids any division by the area.
-/

namespace FromAxioms.RayBundle
noncomputable section
open RayTransport Matrix Curvature Rays Set Filter Topology

/-- A specified affinely parametrized arc, in the smooth chart of the metric. -/
structure Generator (Γ : Conn) (x v : ℝ → Pt) (L : ℝ) : Prop where
  length : 0 ≤ L
  position : ∀ t ∈ Icc 0 L, HasDerivAt x (v t) t
  geodesic : ∀ t ∈ Icc 0 L, HasDerivAt v (-(connection Γ (x t) (v t) *ᵥ v t)) t

def MovesOn (g q : Field) (Γ : Conn) (s : Path) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, HasDerivAt s (rhs g q Γ (s t)) t

private abbrev Fibre := (Fin 3 → Pt) × Pair × Pair
private def pack (p v : Pt) (u : Fibre) : State := (p, Fin.cons v u.1, u.2)
private def rest (z : State) : Fibre := (fun i => z.2.1 i.succ, z.2.2)

/-- Restrict the original bundle equations to the unknowns along the arc. -/
private def transportMap (g q : Field) (Γ : Conn) (p v : Pt) : Fibre →L[ℝ] Fibre :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => rest (rhs g q Γ (pack p v u))
    map_add' := by
      intro u w
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      all_goals
        simp only [rest, rhs, pack, Fin.cons_zero, Fin.cons_succ, Prod.fst_add, Prod.snd_add,
          Pi.add_apply, force, mulVec_add]
        abel
    map_smul' := by
      intro a u
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      all_goals
        simp only [rest, rhs, pack, Fin.cons_zero, Fin.cons_succ, RingHom.id_apply,
          Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, force, mulVec_smul,
          smul_sub, smul_zero, smul_neg] }

variable {g q : Field} {Γ : Conn} {x v : ℝ → Pt} {L : ℝ}

private theorem Generator.continuous_map (h : Generator Γ x v L) (g q : Field) :
    ContinuousOn (fun t => transportMap g q Γ (x t) (v t)) (Icc 0 L) := by
  have hx : ContinuousOn x (Icc 0 L) := fun t ht => (h.position t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc 0 L) := fun t ht => (h.geodesic t ht).continuousAt.continuousWithinAt
  refine continuousOn_clm_apply.mpr fun u => ?_
  have hu : ContinuousOn (fun t => pack (x t) (v t) u) (Icc 0 L) := by
    refine hx.prodMk (ContinuousOn.prodMk (continuousOn_pi.mpr ?_) continuousOn_const)
    intro i
    cases i using Fin.cases with
    | zero => exact hv
    | succ j => simpa only [Fin.cons_succ] using
        (continuousOn_const (s := Icc (0 : ℝ) L) (c := u.1 j))
  have hr : Continuous rest := by unfold rest; fun_prop
  exact hr.comp_continuousOn ((regular g q Γ).continuous.comp_continuousOn hu)


theorem split_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {y : ℝ → E × F} {w : E × F} {t : ℝ}
    (h : HasDerivAt y w t) :
    HasDerivAt (fun r => (y r).1) w.1 t ∧ HasDerivAt (fun r => (y r).2) w.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h,
   (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h⟩

theorem Generator.lift (h : Generator Γ x v L) (g q : Field) (z : State)
    (hp : z.1 = x 0) (hv : z.2.1 0 = v 0) :
    ∃ s, s 0 = z ∧ pos s = x ∧ vel s = v ∧ MovesOn g q Γ s L := by
  obtain ⟨u, hu, du⟩ := LinearContinuation.solve h.length (h.continuous_map g q) (rest z)
  let s := fun t => pack (x t) (v t) (u t)
  refine ⟨s, ?_, rfl, rfl, ?_⟩
  · simp only [s, pack, hu, ← hp, ← hv]
    change (z.1, Fin.cons (z.2.1 0) (Fin.tail z.2.1), z.2.2) = z
    rw [Fin.cons_self_tail]
  intro t ht
  have d : HasDerivAt u (rest (rhs g q Γ (s t))) t := du t ht
  have df : HasDerivAt (fun r => (s r).2.1) (rhs g q Γ (s t)).2.1 t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero =>
      change HasDerivAt v (0 - connection Γ (x t) (v t) *ᵥ v t) t
      rw [zero_sub]
      exact h.geodesic t ht
    | succ j => exact hasDerivAt_pi.mp (split_deriv d).1 j
  exact (h.position t ht).prodMk (df.prodMk (split_deriv d).2)

variable {s r : Path}

/-- Uniqueness on every common closed interval follows from local Lipschitz
continuity on the compact union of the two trajectories. -/
theorem MovesOn.unique (hs : MovesOn g q Γ s L) (hr : MovesOn g q Γ r L)
    (he : s 0 = r 0) : EqOn s r (Icc 0 L) := by
  have cs : ContinuousOn s (Icc 0 L) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have cr : ContinuousOn r (Icc 0 L) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  have hc := (isCompact_Icc.image_of_continuousOn cs).union
    (isCompact_Icc.image_of_continuousOn cr)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (regular g q Γ).locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => rhs g q Γ)
    (fun _ _ => hK) cs (fun t ht => (hs t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl (mem_image_of_mem s (Ico_subset_Icc_self ht))) cr
    (fun t ht => (hr t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr (mem_image_of_mem r (Ico_subset_Icc_self ht))) he


theorem MovesOn.restrict (h : MovesOn g q Γ s L) {a : ℝ} (ha : a ≤ L) :
    MovesOn g q Γ s a := fun t ht => h t (Icc_subset_Icc_right ha ht)

/-- Continue the chosen local solution, including its choice of initial screen.
The overlap statement allows a zero-length generator. -/
theorem Generator.extend (h : Generator (LC g q) x v L)
    (hr : Pencil g q (x 0) (v 0) r) :
    ∃ s, Starts (x 0) (v 0) s ∧ pos s = x ∧ vel s = v ∧ MovesOn g q (LC g q) s L ∧
      ∃ ε > (0 : ℝ), EqOn s r (Icc 0 (min L ε)) := by
  obtain ⟨l, e, hf, h₀⟩ := hr.start
  obtain ⟨s, hs, hx, hv, hm⟩ := h.lift g q (r 0) (by rw [h₀]; rfl) (by rw [h₀]; rfl)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hr.motion
  refine ⟨s, ⟨l, e, hf, hs.trans h₀⟩, hx, hv, hm, δ / 2, by positivity,
    (hm.restrict (min_le_left _ _)).unique ?_ hs⟩
  intro t ht
  apply hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2.trans (min_le_right _ _)]

end
end FromAxioms.RayBundle
