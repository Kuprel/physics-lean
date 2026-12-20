import math.BMNUnits

/-!
# Extracting the weak coupling coefficients from actual energy levels
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Filter Topology

def Expansion (f : ℝ → ℝ) (a b : ℝ) :=
  Tendsto (fun g => f g / g) (𝓝[>] 0) (𝓝 a) ∧
  Tendsto (fun g => (f g - g*a)/g^2) (𝓝[>] 0) (𝓝 b)

theorem expansion_of_bound {f : ℝ → ℝ} {a b C : ℝ}
    (h : ∀ᶠ g in 𝓝[>] (0:ℝ), |f g - (g*a + g^2*b)| ≤ C*g^3) : Expansion f a b := by
  have l : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have d : Tendsto (fun g => (f g-g*a)/g^2) (𝓝[>] 0) (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have u : Tendsto (fun g => C*g) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using l.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [h,self_mem_nhdsWithin] with g hg gp
    have p : 0 < g := gp
    rw [Real.norm_eq_abs,show (f g-g*a)/g^2-b = (f g-(g*a+g^2*b))/g^2 by field_simp; ring,
      abs_div,abs_of_pos (by positivity : 0 < g^2),div_le_iff₀ (by positivity)]
    exact hg.trans_eq (by ring)
  refine ⟨?_,d⟩
  have r := (l.mul d).const_add a
  rw [zero_mul,add_zero] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  have p : 0 < g := hg
  field_simp
  ring

theorem unique_expansion {f : ℝ → ℝ} {a b c d : ℝ}
    (h : Expansion f a b) (k : Expansion f c d) : a = c ∧ b = d := by
  have e := tendsto_nhds_unique h.1 k.1
  subst c
  exact ⟨rfl,tendsto_nhds_unique h.2 k.2⟩

theorem string_expansion (n : ℕ) :
    Expansion (fun g => bulkShift g n) ((n:ℝ)^2) (-(n:ℝ)^4/4) := by
  apply expansion_of_bound (C := (n:ℝ)^6/8)
  filter_upwards [self_mem_nhdsWithin] with g hg
  have p : 0 < g := hg
  obtain ⟨lo,hi⟩ := bulk_bounds p.le n
  rw [show g*(n:ℝ)^2+g^2*(-(n:ℝ)^4/4) = g*n^2-g^2*n^4/4 by ring,abs_of_nonneg lo]
  exact hi.trans_eq (by ring)

theorem particle_expansion {J n : ℕ} (hJ : 2 ≤ J) (h : 2*n ≤ J) :
    ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, Actual J g (f g)) ∧
      Expansion f (firstCoeff J n) (secondCoeff J n) := by
  have r (g : ℝ) : ∃ a, |g| ≤ window J n →
      Actual J g a ∧ |a-quadratic J n g| ≤ constant J n * |g|^3 := by
    by_cases e : |g| ≤ window J n
    · obtain ⟨a,ha⟩ := actual_bound hJ h e
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun p => (e p).elim⟩
  choose f hf using r
  have a : ∀ᶠ g in 𝓝[>] (0:ℝ), Actual J g (f g) ∧
      |f g-quadratic J n g| ≤ constant J n * g^3 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (window_pos hJ h))] with g hp hl
    have p : 0 < g := hp
    have q : g < window J n := hl
    simpa only [abs_of_pos p] using hf g (by rw [abs_of_pos p]; exact q.le)
  exact ⟨f,a.mono fun _ k => k.1,expansion_of_bound (C := constant J n)
    (a.mono fun _ k => k.2)⟩

end
end Theory.PlaneWave
