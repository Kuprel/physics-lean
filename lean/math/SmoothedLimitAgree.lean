import math.SmoothedLimit

/-!
# Indistinguishable tables give indistinguishable smooth predictions

Compare two families of cyclic systems, for example two independently regulated
theories at the same value of their regulators. If the difference of every separated
table entry tends to zero, then the difference of the responses to every smooth
compactly supported source tends to zero. Neither family needs to converge, and no
identification of states between the two families is used. When both tables converge
to regular limits, the converse holds as well.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary WightmanDomain SpatialSource MeasureTheory Filter Topology Set
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] {J : Source X}

/-- In one system the slice integrand is continuous and bounded by the source. -/
theorem slice_integrand (Q : System X) (w : List (Option ℝ)) (pre : List (Symbol X)) (u : ℝ) :
    Continuous (fun x => J.val (u, x) * itab J w (fun v => Q.M.table (pre ++ some x :: v))) ∧
    ∀ x, ‖J.val (u, x) * itab J w (fun v => Q.M.table (pre ++ some x :: v))‖ ≤
      ‖J.val (u, x)‖ * wordWeight J w := by
  have e (x : X) : itab J w (fun v => Q.M.table (pre ++ some x :: v)) =
      ⟪Q.M.state (some x :: pre.reverse), Q.M.sstate J w⟫_ℂ := by
    have t := Q.M.itab_table (J := J) Q.cont w (pre ++ [some x])
    simp only [List.append_assoc, List.singleton_append, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append] at t
    exact t
  simp only [e]
  refine ⟨(slice_cont J u).mul (Continuous.inner ?_ continuous_const), fun x => ?_⟩
  · show Continuous fun x => Q.M.T (Q.M.A x (Q.M.T (Q.M.state pre.reverse)))
    exact Q.M.T.continuous.comp (Q.cont.clm_apply continuous_const)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    exact (mul_le_mul (Q.M.state_bound _) (Q.M.sstate_le J w) (norm_nonneg _) zero_le_one).trans
      (one_mul _).le

theorem slice_integrable (Q : System X) (w : List (Option ℝ)) (pre : List (Symbol X)) (u : ℝ) :
    Integrable (fun x => J.val (u, x) * itab J w (fun v => Q.M.table (pre ++ some x :: v))) :=
  Integrable.mono' (cost_int J (f := fun _ => wordWeight J w) continuous_const u)
    (slice_integrand (J := J) Q w pre u).1.aestronglyMeasurable
    (ae_of_all _ (slice_integrand (J := J) Q w pre u).2)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- Vanishing table differences give vanishing differences of every iterated slice integral. -/
theorem itab_agree (Q Q' : ι → System X)
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v - (Q' k).M.table v) l (𝓝 0)) :
    ∀ (w : List (Option ℝ)) (pre : List (Symbol X)),
      Tendsto (fun k => itab J w (fun v => (Q k).M.table (pre ++ v)) -
        itab J w (fun v => (Q' k).M.table (pre ++ v))) l (𝓝 0)
  | [], pre => by simpa [itab] using h pre
  | none :: w, pre => by
    have t := itab_agree Q Q' h w (pre ++ [none])
    simp only [List.append_assoc, List.singleton_append] at t
    exact t
  | some u :: w, pre => by
    show Tendsto (fun k =>
      (∫ x, J.val (u, x) * itab J w (fun v => (Q k).M.table (pre ++ some x :: v))) -
        ∫ x, J.val (u, x) * itab J w (fun v => (Q' k).M.table (pre ++ some x :: v))) l (𝓝 0)
    have e (k : ι) :
        (∫ x, J.val (u, x) * itab J w (fun v => (Q k).M.table (pre ++ some x :: v))) -
          ∫ x, J.val (u, x) * itab J w (fun v => (Q' k).M.table (pre ++ some x :: v)) =
        ∫ x, (J.val (u, x) * itab J w (fun v => (Q k).M.table (pre ++ some x :: v)) -
          J.val (u, x) * itab J w (fun v => (Q' k).M.table (pre ++ some x :: v))) :=
      (integral_sub (slice_integrable (Q k) w pre u) (slice_integrable (Q' k) w pre u)).symm
    simp only [e]
    have z : (∫ _ : X, (0 : ℂ)) = 0 := by simp
    rw [← z]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖J.val (u, x)‖ * (2 * wordWeight J w)) (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => ae_of_all _ fun x => ?_)
      (cost_int J (f := fun _ => 2 * wordWeight J w) continuous_const u) (ae_of_all _ fun x => ?_)
    · exact ((slice_integrand (J := J) (Q k) w pre u).1.sub
        (slice_integrand (J := J) (Q' k) w pre u).1).aestronglyMeasurable
    · have a := (slice_integrand (J := J) (Q k) w pre u).2 x
      have b := (slice_integrand (J := J) (Q' k) w pre u).2 x
      refine (norm_sub_le _ _).trans ?_
      calc _ ≤ ‖J.val (u, x)‖ * wordWeight J w + ‖J.val (u, x)‖ * wordWeight J w := add_le_add a b
        _ = ‖J.val (u, x)‖ * (2 * wordWeight J w) := by ring
    · have t := itab_agree Q Q' h w (pre ++ [some x])
      simp only [List.append_assoc, List.singleton_append] at t
      simpa [mul_sub] using t.const_mul (J.val (u, x))

theorem ptab_agree (Q Q' : ι → System X)
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v - (Q' k).M.table v) l (𝓝 0))
    (p : Words (Option ℝ)) :
    Tendsto (fun k => ptab J p (Q k).M.table - ptab J p (Q' k).M.table) l (𝓝 0) := by
  have t := tendsto_finsetSum p.support
    (fun w _ => (itab_agree (J := J) Q Q' h w []).const_mul (p w))
  simpa [ptab, Finsupp.sum, Finset.sum_sub_distrib, mul_sub] using t

/-- **Two regulated theories.** If every separated table entry of two families of systems
becomes indistinguishable, so does the response to every smooth compactly supported source.
Neither family needs to converge. -/
theorem sources_agree (Q Q' : ι → System X)
    (h : ∀ v, Tendsto (fun k => (Q k).M.table v - (Q' k).M.table v) l (𝓝 0)) (J : Source X) :
    Tendsto (fun k => Sample.sources (Q k).cyclic J - Sample.sources (Q' k).cyclic J) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := sources_near J (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (ptab_agree (J := J) Q Q' h p) (ε/3) (by positivity)]
    with k hk
  rw [dist_zero_right] at hk ⊢
  rw [← (Q k).M.vacuum_packet (Q k).cont p, ← (Q' k).M.vacuum_packet (Q' k).cont p] at hk
  have a := hp (Q k)
  have b := hp (Q' k)
  set S := Sample.sources (Q k).cyclic J
  set S' := Sample.sources (Q' k).cyclic J
  set P := ⟪(Q k).M.Ω, (Q k).M.svector J p⟫_ℂ
  set P' := ⟪(Q' k).M.Ω, (Q' k).M.svector J p⟫_ℂ
  calc ‖S - S'‖ = ‖(S - P) - (S' - P') + (P - P')‖ := by congr 1; ring
    _ ≤ ‖S - P‖ + ‖S' - P'‖ + ‖P - P'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ < ε/3 + ε/3 + ε/3 := add_lt_add_of_le_of_lt (add_le_add a b) hk
    _ = ε := by ring

/-- When both tables converge to regular limits, asymptotic agreement of the separated
tables is equivalent to asymptotic agreement of every smooth response. -/
theorem agree_iff_sources [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]
    [l.NeBot] (Q Q' : ι → System X) {s t : Table X}
    (hs : ∀ v, Tendsto (fun k => (Q k).M.table v) l (𝓝 (s v)))
    (ht : ∀ v, Tendsto (fun k => (Q' k).M.table v) l (𝓝 (t v)))
    (rs : Regular s) (rt : Regular t) :
    Agree l (fun k => (Q k).M.table) (fun k => (Q' k).M.table) ↔
      ∀ J : Source X, Tendsto (fun k => Sample.sources (Q k).cyclic J -
        Sample.sources (Q' k).cyclic J) l (𝓝 0) := by
  constructor
  · exact fun h J => sources_agree Q Q' h J
  · intro h
    obtain ⟨a, ha⟩ := sources_reconstructed Q hs rs
    obtain ⟨b, hb⟩ := sources_reconstructed Q' ht rt
    have e (J : Source X) : a.sources J = b.sources J :=
      sub_eq_zero.mp (tendsto_nhds_unique ((ha J).sub (hb J)) (h J))
    have st : s = t := (a.detect b rs rt (zero_lt_one : (0:ℝ) < 1)).mp
      (fun _ _ _ _ => Eventually.frequently (Eventually.of_forall fun _ => e _))
    exact (agree_iff (tendsto_pi_nhds.mpr hs) (tendsto_pi_nhds.mpr ht)).mpr st

namespace Pulse

/-- The smooth responses of the even and the odd system differ by an amount that tends
to zero for every source, although their exact tables always differ. -/
theorem smooth_agree (J : Source ℝ) :
    Tendsto (fun n => Sample.sources (system (2*n)).cyclic J -
      Sample.sources (system (2*n+1)).cyclic J) atTop (𝓝 0) := by
  refine sources_agree (fun n => system (2*n)) (fun n => system (2*n+1)) (fun v => ?_) J
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => bound n v) ?_
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 2

end Pulse

end
end Theory.EuclideanWord
