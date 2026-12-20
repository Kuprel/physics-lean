import math.PacketLoss

/-!
# One source distinguishes every rank and the infinite limit

For a broad test the quadratic coefficients are strictly ordered.
Analyticity then allows a single real strength, as small as desired,
to distinguish the actual complex amplitudes for every pair of cutoffs.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open SpatialSource Set Filter Topology
open scoped ContDiff

def atDepth (J : Pulse) (m : Depth) := functional time (device m) ground J

theorem read_rank (n : ℕ) [NeZero n] (J : Pulse) :
    atDepth J (↑(n-1) : Depth) = matrixZ n J := (equal_functional n J).symm

theorem read_top (J : Pulse) : atDepth J ⊤ = interiorZ J := rfl

def strength (J : Pulse) (m : Depth) (z : ℂ) := atDepth (SpatialSource.scale J z) m

theorem analytic_strength (J : Pulse) (m : Depth) : AnalyticOnNhd ℂ (strength J m) univ := by
  obtain ⟨_,_,hc⟩ := covered J
  exact AnalyticSelection.all_of_series (expansion time ground (device_cont m) hc)

theorem distinct {g : Location → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (h : Broad g) : Function.Injective (strength (realTest hg hk)) := by
  obtain ⟨R,hr,hc⟩ := covered (realTest hg hk)
  intro m n e
  have a := read_coefficients time time ground ground (device_cont m) (device_cont n) hc
    (Eventually.of_forall fun z => congrFun e z)
  exact (strict_loss hg hk hr hc h).injective (congrArg Complex.re (congrFun a 2))

abbrev Contrast := {p : Depth × Depth // p.1 ≠ p.2}

theorem identify {S : Set Location} (hs : IsOpen S) (hne : S.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ J : Pulse, tsupport J.val ⊆ S ∧ (∀ q, (J.val q).im = 0 ∧ ‖J.val q‖ < ε) ∧
      Function.Injective (atDepth J) := by
  obtain ⟨g,hg,hk,hsub,h⟩ := all_charges hs hne
  let J := realTest hg hk
  obtain ⟨M,hM⟩ := hg.continuous.norm.bddAbove_range_of_hasCompactSupport (hk.comp_left norm_zero)
  have hp : 0 < |M| + 1 := by positivity
  obtain ⟨t,ht,htest⟩ := AnalyticSelection.common
    (fun i : Contrast => analytic_strength J i.val.1)
    (fun i : Contrast => analytic_strength J i.val.2)
    (fun i => (distinct hg hk h).ne i.property) (div_pos he hp)
  refine ⟨SpatialSource.scale J t,?_,fun q => ?_,?_⟩
  · refine Subset.trans (closure_mono ?_) hsub
    intro q hq
    exact fun eq => hq (by simp [SpatialSource.scale,J,realTest,show g q = 0 from eq])
  · change ((t:ℂ) * (g q : ℂ)).im = 0 ∧ ‖(t:ℂ) * (g q : ℂ)‖ < ε
    refine ⟨by simp, ?_⟩
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    apply lt_of_le_of_lt _ ((lt_div_iff₀ hp).mp ht.2)
    exact mul_le_mul_of_nonneg_left ((hM (mem_range_self q)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) ht.1.le
  intro a b e
  exact of_not_not fun ne => htest ⟨(a,b),ne⟩ e

theorem rank_test {S : Set Location} (hs : IsOpen S) (hne : S.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ J : Pulse, tsupport J.val ⊆ S ∧ (∀ q, (J.val q).im = 0 ∧ ‖J.val q‖ < ε) ∧
      Function.Injective (fun n : ℕ => matrixZ (n+2) J) ∧
      ∀ n : ℕ, matrixZ (n+2) J ≠ interiorZ J := by
  obtain ⟨J,hj,hb,hi⟩ := identify hs hne he
  refine ⟨J,hj,hb,?_,fun n => ?_⟩
  · intro n m h
    change matrixZ (n+2) J = matrixZ (m+2) J at h
    rw [← read_rank,← read_rank] at h
    have e : n+2-1 = m+2-1 := WithTop.coe_injective (hi h)
    omega
  rw [← read_rank,← read_top]
  exact hi.ne (WithTop.coe_lt_top (n+2-1)).ne

end
end Theory.KaluzaKlein
