import physics.BMNBESCrossover

/-!
# The energy fraction identifies the limiting microscopic coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology

variable {ι : Type*} {l : Filter ι} {H : ι → ℝ} {h : ℝ}

theorem curve_iff (a : ∀ᶠ i in l, 0 < H i) (hh : 0 ≤ h) :
    Tendsto (fun i => curve (H i)) l (𝓝 (curve h)) ↔ Tendsto H l (𝓝 h) := by
  refine ⟨fun b => tendsto_order.mpr ⟨?_,?_⟩,fun t => (curve_cont.tendsto _).comp t⟩
  · intro c hc
    by_cases q : 0 < c
    · have u := curve_strict q (q.trans hc) hc
      filter_upwards [a,b.eventually (lt_mem_nhds u)] with i hi v
      exact (curve_strict.lt_iff_lt q hi).mp v
    exact a.mono (fun _ hi => (le_of_not_gt q).trans_lt hi)
  intro c hc
  have p := hh.trans_lt hc
  have v : curve h < curve c := by
    rcases hh.eq_or_lt with e|e
    · rw [← e,curve_zero]; exact curve_pos p
    exact curve_strict e p hc
  filter_upwards [a,b.eventually (gt_mem_nhds v)] with i hi u
  exact (curve_strict.lt_iff_lt hi p).mp u

theorem curve_one_iff (a : ∀ᶠ i in l, 0 < H i) :
    Tendsto (fun i => curve (H i)) l (𝓝 1) ↔ Tendsto H l atTop := by
  refine ⟨fun b => tendsto_atTop.2 ?_,fun t => curve_strong.comp t⟩
  intro c
  by_cases q : 0 < c
  · filter_upwards [a,b.eventually (lt_mem_nhds (curve_lt q))] with i hi u
    exact ((curve_strict.lt_iff_lt q hi).mp u).le
  exact a.mono (fun _ hi => (le_of_not_gt q).trans hi.le)

variable {g : ℕ → ℝ} {n : ℕ} {b : ℝ}

theorem fraction_iff (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n) (b : ℝ) :
    Tendsto (fun J => fraction J n (g J)) atTop (𝓝 b) ↔
      Tendsto (fun J => curve (coupling J (g J))) atTop (𝓝 b) := by
  have t := crossover_error a hn
  constructor
  · intro s
    simpa only [sub_sub_cancel,sub_zero] using s.sub t
  intro s
  simpa only [sub_add_cancel,zero_add] using t.add s

theorem identify (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n) (hh : 0 ≤ h) :
    Tendsto (fun J => fraction J n (g J)) atTop (𝓝 (curve h)) ↔
      Tendsto (fun J => coupling J (g J)) atTop (𝓝 h) :=
  (fraction_iff a hn _).trans (curve_iff (couplings_pos a) hh)

theorem string_fraction (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n) :
    Tendsto (fun J => fraction J n (g J)) atTop (𝓝 1) ↔
      Tendsto (fun J => coupling J (g J)) atTop atTop :=
  (fraction_iff a hn _).trans (curve_one_iff (couplings_pos a))

theorem weak_fraction (a : Tendsto g atTop (𝓝[>] 0)) (hn : 0 < n)
    (w : Tendsto (fun J => coupling J (g J)) atTop (𝓝 0)) :
    Tendsto (fun J => fraction J n (g J) / coupling J (g J)^2) atTop (𝓝 (4*zetaSum 3)) := by
  have t := (crossover a hn).mul
    (curve_weak.comp (tendsto_nhdsWithin_iff.mpr ⟨w,couplings_pos a⟩))
  rw [one_mul] at t
  apply t.congr'
  filter_upwards [couplings_pos a] with J hJ
  rw [Function.comp_apply,← mul_div_assoc,div_mul_cancel₀ _ (curve_pos hJ).ne']

end
end Theory.PlaneWave.BES
