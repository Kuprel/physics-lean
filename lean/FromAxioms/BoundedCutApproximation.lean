import FromAxioms.VacuumRecovery

/-!
# Approximation for preparations bounded on the earliest cut

At a fixed positive cut separation, the approximating vectors need
only converge in state and admit uniformly bounded preparations from
the complementary algebra at the earliest cut. This supplies all three
integrability conditions, including for the limiting state, as well as
the upper estimate for the earliest entropy. The complementary cocycles
are required for the approximating vectors only.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant Submodule Set Filter Topology CutEntropy MeasureTheory Real
open scoped InnerProductSpace ClosedSubmodule

variable {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : ℝ → Algebra H} (inc : Monotone M) (a : H) (ha : ‖a‖ = 1)
    (cyc : ∀ t, Cyclic (M t) a) {ψ : X → H} (p : Continuous ψ) (u : ∀ x, ‖ψ x‖ = 1)

theorem bounded {y : ℕ → X} {x : X} (lim : Tendsto y atTop (𝓝 x))
    {h C : ℝ} (hh : 0 ≤ h) (hc : 1 ≤ C) (B : ℕ → M (-h))
    (rep : ∀ n, ψ (y n) = (B n).val a) (norm : ∀ n, ‖(B n).val‖^2 ≤ C)
    (reg : ∀ n, ∃ (A : Motion H) (L : ℝ → ℝ),
      Nonempty (Motion.Regular A (ψ (y n))
        ((system M inc a ha cyc p u).entropy spectralMeasure (y n)) L h)) :
    Approximable H ((system M inc a ha cyc p u).entropy spectralMeasure x) h := by
  let G := system M inc a ha cyc p u
  let b := fun r : Param => C*(1+(r:ℝ)^2)⁻¹
  have cap (n : ℕ) (r : Param) : G.deficit (y n) (-h) r ≤ b r := by
    unfold b
    rw [← div_eq_mul_inv]
    exact (deficit_le inc a ha cyc p u hc (B n) (rep n) (norm n) r).trans
      (div_le_div_of_nonneg_left (by linarith) (by positivity)
        (by nlinarith only [show 0 < (r:ℝ) from r.property]))
  have finite (z : X) (hz : ∀ r, G.deficit z (-h) r ≤ b r) :
      G.FiniteAt spectralMeasure z h := by
    have integr (t) (ht : -h ≤ t) : Integrable (G.deficit z t) spectralMeasure := by
      refine (integral_bound C).mono' (spectral_continuity inc a ha cyc p u z t).aestronglyMeasurable
        (ae_of_all _ fun r => ?_)
      rw [Real.norm_of_nonneg (G.nonneg z t r)]
      exact (G.decreasing z ht r).trans (hz r)
    exact ⟨integr _ le_rfl,integr _ (by linarith),integr _ (by linarith)⟩
  have atx := finite x (fun r => le_of_tendsto
    ((G.continuous (-h) r).continuousAt.tendsto.comp lim) (.of_forall fun n => cap n r))
  refine Graphs.approximate hh atx (fun n => finite (y n) (cap n)) lim ?_ ?_
  · intro δ hδ
    have lu := recover inc a ha cyc p u lim hc B rep norm
    exact (lu.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).mono fun _ hn => hn.le
  intro n
  obtain ⟨A,L,hAL⟩ := reg n
  exact ⟨A,ψ (y n),L,hAL⟩
end
end FromAxioms.RelativeGraph
