import FromAxioms.PeriodicLimit

/-!
# Removing the zero mode

The Fourier cell at n=0 has an exact weight even as the mass tends
to zero. Nonzero modes admit a common integrable estimate for boxes
of bounded aspect ratio, including each fixed rectangular box.
-/
namespace FromAxioms.PeriodicVacuum
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open MomentumEndpoint

theorem node_zero (g : Grid) (n : Z) : g.node n = 0 ↔ n = 0 := by
  simp [funext_iff,Grid.node,fun i => (g.pos i).ne']

def zeroMode (g : Grid) (m : ℝ) (f : Test) := (g.weight / (2*m)) • f (0,m)

theorem zero_eval {m : ℝ} (hm : 0 < m) (g : Grid) (f : Test) :
    (g.weight : ℂ) * value m f (g.node 0) = zeroMode g m f := by
  have h : energy m 0 = m := by simp [energy,Real.sqrt_sq hm.le]
  rw [(node_zero g 0).mpr rfl,value,onShell,h,zeroMode,div_eq_mul_inv,← smul_smul]
  simp only [Complex.real_smul]

open scoped Classical in
def omitZero (m : ℝ) (f : Test) (k : K) := if k = 0 then 0 else value m f k

theorem omit_meas (m : ℝ) (f : Test) : Measurable (omitZero m f) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (measurable m f)

def rest (g : Grid) (m : ℝ) (f : Test) :=
  ∑' n, (g.weight : ℂ) * omitZero m f (g.node n)

theorem separate {m : ℝ} (hm : 0 < m) (g : Grid) (f : Test) :
    modeSum g m f = zeroMode g m f + rest g m f := by
  rw [modeSum,(mode_series hm g f).summable.tsum_eq_add_tsum_ite 0,zero_eval hm,rest]
  congr 1
  apply tsum_congr
  intro n
  simp [omitZero,node_zero,mul_ite]

def Shape (g : Grid) (R : ℝ) := ∀ i, ‖g.step‖ ≤ R * g.step i

theorem has_shape (g : Grid) : ∃ R : ℝ, 0 < R ∧ Shape g R := by
  obtain ⟨R,hR⟩ := (Set.finite_range (fun i => ‖g.step‖ / g.step i)).bddAbove
  refine ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun i => ?_⟩
  exact (div_le_iff₀ (g.pos i)).mp ((hR (mem_range_self i)).trans (le_max_left _ _))

theorem shape_lower {g : Grid} {R : ℝ} (hr : 0 < R) (hg : Shape g R) (k : K)
    (hk : g.snap k ≠ 0) : ‖k‖ ≤ (1+R) * ‖g.snap k‖ := by
  have h : g.index k ≠ 0 := ((node_zero g (g.index k)).not.mp hk)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have h1 : (1:ℝ) ≤ |((g.index k i : ℤ) : ℝ)| := by
    change g.index k i ≠ 0 at hi
    exact_mod_cast (show (1:ℤ) ≤ |g.index k i| by have := abs_pos.mpr hi; omega)
  have he := norm_le_pi_norm (g.snap k) i
  rw [Grid.snap,Grid.node,Real.norm_eq_abs,abs_mul,abs_of_pos (g.pos i)] at he
  have ht : g.step i ≤ ‖g.snap k‖ := (le_mul_of_one_le_left (g.pos i).le h1).trans he
  have hs := (hg i).trans (mul_le_mul_of_nonneg_left ht hr.le)
  linarith [norm_le_norm_sub_add k (g.snap k),g.error k]


theorem rest_bound {g : Grid} {R C : ℝ} (hr : 0 < R) (hg : Shape g R) (hc : ‖g.step‖ ≤ C)
    (m : ℝ) (f : Test) : ∀ᵐ k, ‖omitZero m f (g.snap k)‖ ≤
      ((1+R) * (1+C)^4 * size f) * major k := by
  filter_upwards [Measure.ae_ne (volume : Measure K) 0] with k hk
  have hs := size_pos f
  have hm := major_nonneg k
  unfold omitZero
  split
  · rw [norm_zero]
    positivity
  next hn =>
    have hp : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have he : 0 < energy m (g.snap k) :=
      (norm_pos_iff.mpr hn).trans_le (lower m _)
    have hd : 0 ≤ decay (g.snap k) := by unfold decay; positivity
    refine (value_le _ _ _).trans ?_
    calc
      _ ≤ ((1+R) * ‖k‖⁻¹) * ((1+C)^4 * decay k * size f) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · rw [← div_eq_mul_inv,le_div_iff₀ hp,inv_mul_le_iff₀ (by positivity)]
          refine (shape_lower hr hg k hn).trans ?_
          rw [mul_comm (2 * energy _ _)]
          exact mul_le_mul_of_nonneg_left (by linarith [lower m (g.snap k)]) (by positivity)
        · exact mul_le_mul_of_nonneg_right (decay_snap g hc k) hs
      _ = _ := by unfold major; ring

theorem rest_series (m : ℝ) (g : Grid) (f : Test) :
    HasSum (fun n => (g.weight : ℂ) * omitZero m f (g.node n))
      (∫ k, omitZero m f (g.snap k)) := by
  obtain ⟨R,hr,hg⟩ := has_shape g
  exact g.integrate _ ((endpoint.const_mul _).mono'
    ((omit_meas m f).comp g.snap_measurable).aestronglyMeasurable
    (rest_bound hr hg le_rfl m f))


end
end FromAxioms.PeriodicVacuum
