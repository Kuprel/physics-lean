import FromAxioms.SurfaceCuts

/-!
# Area by local sampling and monogamy for geometric cuts

Integrate the separation probability on a finite-area carrier U.
For a finite list of competitors one may take the union of their
surfaces. The entropy proof uses the pointwise limit directly and
therefore needs no measurability of the sampling kernels in the center.
-/
namespace FromAxioms.HomologyCuts.SurfaceCuts
open MeasureTheory Set Filter Topology
noncomputable section
variable {V B : Type*} [MeasurableSpace V] (M : SurfaceCuts V B)
    {x y z : V → Bool}

theorem area_limit (hx : M.valid x) {U : Set V} (sub : M.surface x ⊆ U)
    (fin : M.H U ≠ ⊤) (hm : ∀ n, Measurable (fun p => (M.sample p n).real (inside x))) :
    Tendsto (fun n => ∫ p in U, 2 * perimeter ((M.sample p n).prod (M.sample p n)) x ∂M.H)
      atTop (𝓝 (M.H.real (M.surface x))) := by
  let _ := M.prob
  have he : (∫ p in U, M.mark x p ∂M.H) = M.H.real (M.surface x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      Set.indicator_of_notMem (mt (fun h => sub h) hp) _)).trans (M.area hx).symm
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) _
    (integrableOn_const fin).integrable
  · intro n
    filter_upwards with p
    have h : (M.sample p n).real (inside x) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    rw [pair_probability _ _ (M.meas x hx),Real.norm_eq_abs,abs_of_nonneg
      (by have := sub_nonneg.mpr h; have hu : 0 ≤ (M.sample p n).real (inside x) :=
            measureReal_nonneg
          positivity)]
    nlinarith [sq_nonneg (2 * (M.sample p n).real (inside x) - 1)]
  · apply ae_restrict_of_ae
    filter_upwards [M.regular _ hx] with p hp
    simpa only [mark,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      (surface_limit (M.sample p) (M.meas _ hx) hp).const_mul 2
  · intro n
    simp only [pair_probability _ _ (M.meas _ hx)]
    exact (measurable_const.mul ((measurable_const.mul (hm n)).mul
      (measurable_const.sub (hm n)))).aestronglyMeasurable

theorem regroup_area (hx : M.valid x) (hy : M.valid y) (hz : M.valid z) :
    let p := code x y z
    M.H.real (M.surface (aOnly ∘ p)) + M.H.real (M.surface (bOnly ∘ p)) +
      M.H.real (M.surface (cOnly ∘ p)) + M.H.real (M.surface (union3 ∘ p)) ≤
    M.H.real (M.surface x) + M.H.real (M.surface y) + M.H.real (M.surface z) := by
  have A := M.regroup hx hy hz aOnly
  have B' := M.regroup hx hy hz bOnly
  have C := M.regroup hx hy hz cOnly
  have D := M.regroup hx hy hz union3
  have ab := (M.integrable A).add (M.integrable B')
  have abc := ab.add (M.integrable C)
  have xy := (M.integrable hx).add (M.integrable hy)
  dsimp only
  rw [M.area A,M.area B',M.area C,M.area D,M.area hx,M.area hy,M.area hz,
    ← integral_add' (M.integrable A) (M.integrable B'),
    ← integral_add' ab (M.integrable C),← integral_add' abc (M.integrable D),
    ← integral_add' (M.integrable hx) (M.integrable hy),← integral_add' xy (M.integrable hz)]
  apply integral_mono_ae (abc.add (M.integrable D)) (xy.add (M.integrable hz))
  filter_upwards [M.interfaces hx hy hz] with p hp
  obtain ⟨w,hw,h⟩ := hp
  simp only [Pi.add_apply]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
  simp only [add_div,h aOnly,h bOnly,h cOnly,h union3,
    show M.mark x p / 2 = _ from h first, show M.mark y p / 2 = _ from h second,
    show M.mark z p / 2 = _ from h third]
  simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast mmi_bits i j) (hw i j)

theorem monogamy (A B' C : B → Bool)
    (ab : ∀ i, (A i && B' i) = false) (ac : ∀ i, (A i && C i) = false)
    (bc : ∀ i, (B' i && C i) = false) :
    M.entropy A + M.entropy B' + M.entropy C + M.entropy (fun b => A b || B' b || C b) ≤
      M.entropy (fun b => A b || B' b) + M.entropy (fun b => A b || C b) +
        M.entropy (fun b => B' b || C b) := by
  obtain ⟨x,hxb,hx,vx⟩ := M.minimum (fun b => A b || B' b)
  obtain ⟨y,hyb,hy,vy⟩ := M.minimum (fun b => A b || C b)
  obtain ⟨z,hzb,hz,vz⟩ := M.minimum (fun b => B' b || C b)
  let p := code x y z
  have atBoundary (i : B) : aOnly (p (M.boundary i)) = A i ∧ bOnly (p (M.boundary i)) = B' i ∧
      cOnly (p (M.boundary i)) = C i ∧ union3 (p (M.boundary i)) = (A i || B' i || C i) := by
    have e : p (M.boundary i) = (A i || B' i, A i || C i, B' i || C i) :=
      Prod.ext (congrFun hxb i) (Prod.ext (congrFun hyb i) (congrFun hzb i))
    rw [e]
    exact labels _ _ _ (ab i) (ac i) (bc i)
  have bnd := add_le_add (add_le_add (add_le_add (M.lower (aOnly ∘ p) (M.regroup vx vy vz aOnly))
    (M.lower (bOnly ∘ p) (M.regroup vx vy vz bOnly)))
    (M.lower (cOnly ∘ p) (M.regroup vx vy vz cOnly)))
    (M.lower (union3 ∘ p) (M.regroup vx vy vz union3))
  rw [show (aOnly ∘ p) ∘ M.boundary = A from funext fun i => (atBoundary i).1,
    show (bOnly ∘ p) ∘ M.boundary = B' from funext fun i => (atBoundary i).2.1,
    show (cOnly ∘ p) ∘ M.boundary = C from funext fun i => (atBoundary i).2.2.1,
    show (union3 ∘ p) ∘ M.boundary = (fun i => A i || B' i || C i) from
      funext fun i => (atBoundary i).2.2.2] at bnd
  rw [← hx,← hy,← hz]
  exact bnd.trans (M.regroup_area vx vy vz)
end
end FromAxioms.HomologyCuts.SurfaceCuts
