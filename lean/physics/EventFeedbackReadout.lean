import math.EventFeedbackReadout

/-!
# A quantum reading predicted from another without a time label

On the first half cycle of the light clock, one light return fixes the
light phase. In every coupled history the solved equations then give
proper time, the scale and the curvature at that event, and so the
return of the matter clock. A light return and a matter return at one
event also fix the coupling. The forecasts use only the preparation,
the two gaps and returns: no time label, and in the second case no
coupling either.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

/-! ## The example with a known coupling -/

/-- Unit gaps, matter population `18/25` and light population `7/25`. -/
def sample : Pair :=
  Pair.make (p:=18/25) (q:=7/25) one_pos one_pos ⟨by norm_num,by norm_num⟩
    ⟨by norm_num,by norm_num⟩

/-- The coupling of the example. -/
def strength := 75/π^2

theorem strength_pos : 0 < strength := by
  unfold strength
  positivity

theorem sample_values : sample.matter.chance = 18/25 ∧ sample.light.chance = 7/25 ∧
    sample.m = 1 ∧ sample.ν = 1 :=
  ⟨Spin.realizes (18/25) ⟨by norm_num,by norm_num⟩,Spin.realizes (7/25) ⟨by norm_num,by norm_num⟩,
    rfl,rfl⟩

theorem sample_source : sample.source.A = 18/25 ∧ sample.source.B = 7/25 := by
  refine ⟨?_,?_⟩
  · change sample.m*sample.matter.chance = _
    rw [sample_values.1,sample_values.2.2.1,one_mul]
  change sample.ν*sample.light.chance = _
  rw [sample_values.2.1,sample_values.2.2.2,one_mul]

theorem sample_h : (sample.world strength_pos).h = 5/π := by
  have q : strength*(sample.source.A+sample.source.B)/3 = (5/π)^2 := by
    rw [sample_source.1,sample_source.2,strength]
    ring
  change √(strength*(sample.source.A+sample.source.B)/3) = 5/π
  rw [q,sqrt_sq (by positivity)]

theorem sample_coefficient :
    (sample.world strength_pos).κ*(sample.world strength_pos).F.A = 54/π^2 := by
  change strength*sample.source.A = _
  rw [sample_source.1,strength]
  ring

theorem sample_clock : (sample.world strength_pos).proper (π/3) = 2*π/3 ∧
    (sample.world strength_pos).size (π/3) = 19/6 := by
  constructor
  · rw [World.proper,sample_h,sample_coefficient]
    field_simp
    ring
  rw [World.size,sample_h,sample_coefficient]
  field_simp
  ring

theorem sample_light : fringe sample.light.chance (sample.ν*(π/3)) = 499/625 := by
  rw [sample_values.2.1,sample_values.2.2.2,one_mul,fringe,cos_pi_div_three]
  norm_num

theorem sample_matter : fringe sample.matter.chance (sample.m*(2*π/3)) = 247/625 := by
  rw [sample_values.1,sample_values.2.2.1,one_mul,fringe,show 2*π/3 = π-π/3 by ring,
    cos_pi_sub,cos_pi_div_three]
  norm_num

/-- With the scale held at one, proper time would equal the light time and
the same light return would give the matter return `499/625`. -/
theorem sample_static : fringe sample.matter.chance (sample.m*(π/3)) = 499/625 := by
  rw [sample_values.1,sample_values.2.2.1,one_mul,fringe,cos_pi_div_three]
  norm_num

theorem sample_read : sample.lightTime (499/625) = π/3 := by
  have := pi_pos
  rw [← sample_light]
  exact sample.reads (by rw [sample_values.2.2.2]; positivity)
    (by rw [sample_values.2.2.2]; linarith)

theorem sample_forecast : sample.forecast strength_pos (499/625) = 247/625 := by
  rw [Pair.forecast,sample_read,sample_clock.1]
  exact sample_matter

/-- Every admissible history that shows the light return `499/625` on the first
half cycle has matter return `247/625` there, with the scale and curvature below. -/
theorem sample_predicts {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin} {t : ℝ}
    (v : Calibrated T strength) (r : sample.Coupled T C f g) (u : t ∈ C.D)
    (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (L : sample.light.transition (g t) = 499/625) :
    sample.matter.transition (f t) = 247/625 ∧ C.η t = π/3 ∧ C.τ t = 2*π/3 ∧
    C.a t = 19/6 ∧ Lovelock.scalar (jet (C.H t) (C.K t)) = 11664/(6859*π^2) := by
  have ν₁ : sample.ν = 1 := rfl
  have c₀ : 0 ≤ sample.ν*C.η t := by rw [ν₁,one_mul]; exact b₀
  have c₁ : sample.ν*C.η t ≤ π := by rw [ν₁,one_mul]; exact b₁
  have d := r.readout strength_pos v u c₀ c₁
  rw [L,sample_read] at d
  refine ⟨?_,d.1.symm,?_,?_,?_⟩
  · rw [r.predicts strength_pos v u c₀ c₁,L,sample_forecast]
  · rw [d.2.1,sample_clock.1]
  · rw [d.2.2.1,sample_clock.2]
  rw [d.2.2.2,sample_clock.2,sample_values.1,sample_values.2.2.1,strength]
  ring

/-- Some admissible history shows that light return on the first half cycle. -/
theorem sample_attained : ∃ T : Lovelock.Natural, Calibrated T strength ∧
    ∃ C f g, sample.Coupled T C f g ∧ ∃ t ∈ C.D, 0 ≤ C.η t ∧ C.η t ≤ π ∧
      sample.light.transition (g t) = 499/625 := by
  have := pi_pos
  obtain ⟨T,v⟩ := exists_calibrated strength_pos
  obtain ⟨f,g,r⟩ := sample.realization strength_pos v Gauge.standard
  have u : π/3 ∈ (Gauge.standard.curve (sample.world strength_pos)).D :=
    mem_Ici.mpr (by positivity)
  refine ⟨T,v,_,f,g,r,π/3,u,?_,?_,?_⟩
  · show (0:ℝ) ≤ π/3
    positivity
  · show π/3 ≤ π
    linarith
  rw [(r.toMotion.probabilities u).2]
  exact sample_light

/-- Without the half-cycle condition one light return does not fix the matter
return: two events of one admissible history share the light return. -/
theorem sample_branch : ∃ T : Lovelock.Natural, Calibrated T strength ∧
    ∃ C f g, sample.Coupled T C f g ∧ ∃ s ∈ C.D, ∃ t ∈ C.D,
      sample.light.transition (g s) = 499/625 ∧ sample.light.transition (g t) = 499/625 ∧
      sample.matter.transition (f s) = 247/625 ∧ 373/625 < sample.matter.transition (f t) := by
  have := pi_pos
  obtain ⟨T,v⟩ := exists_calibrated strength_pos
  obtain ⟨f,g,r⟩ := sample.realization strength_pos v Gauge.standard
  have us : π/3 ∈ (Gauge.standard.curve (sample.world strength_pos)).D :=
    mem_Ici.mpr (by positivity)
  have ut : 5*π/3 ∈ (Gauge.standard.curve (sample.world strength_pos)).D :=
    mem_Ici.mpr (by positivity)
  have late : (sample.world strength_pos).proper (5*π/3) = 140*π/9 := by
    rw [World.proper,sample_h,sample_coefficient]
    field_simp
    ring
  refine ⟨T,v,_,f,g,r,π/3,us,5*π/3,ut,?_,?_,?_,?_⟩
  · rw [(r.toMotion.probabilities us).2]
    exact sample_light
  · rw [(r.toMotion.probabilities ut).2]
    show fringe sample.light.chance (sample.ν*(5*π/3)) = 499/625
    rw [sample_values.2.1,sample_values.2.2.2,one_mul,fringe,
      show 5*π/3 = -(π/3)+2*π by ring,cos_add_two_pi,cos_neg,cos_pi_div_three]
    norm_num
  · rw [(r.toMotion.probabilities us).1]
    show fringe sample.matter.chance (sample.m*(sample.world strength_pos).proper (π/3)) = _
    rw [sample_clock.1]
    exact sample_matter
  rw [(r.toMotion.probabilities ut).1]
  show 373/625 < fringe sample.matter.chance (sample.m*(sample.world strength_pos).proper (5*π/3))
  have c : 0 < cos (4*π/9) := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  rw [late,sample_values.1,sample_values.2.2.1,one_mul,fringe,
    show 140*π/9 = -(4*π/9)+(8:ℕ)*(2*π) by push_cast; ring,cos_add_nat_mul_two_pi,cos_neg]
  linarith

/-! ## The example with an unknown coupling -/

/-- Rest gap `3/4`, unit light gap, matter population `24/25` and light
population `7/25`. -/
def probe : Pair :=
  Pair.make (m:=3/4) (p:=24/25) (q:=7/25) (by norm_num) one_pos ⟨by norm_num,by norm_num⟩
    ⟨by norm_num,by norm_num⟩

theorem probe_values : probe.matter.chance = 24/25 ∧ probe.light.chance = 7/25 ∧
    probe.m = 3/4 ∧ probe.ν = 1 :=
  ⟨Spin.realizes (24/25) ⟨by norm_num,by norm_num⟩,Spin.realizes (7/25) ⟨by norm_num,by norm_num⟩,
    rfl,rfl⟩

theorem probe_source : probe.source.A = 18/25 ∧ probe.source.B = 7/25 := by
  refine ⟨?_,?_⟩
  · change probe.m*probe.matter.chance = _
    rw [probe_values.1,probe_values.2.2.1]
    norm_num
  change probe.ν*probe.light.chance = _
  rw [probe_values.2.1,probe_values.2.2.2,one_mul]

theorem probe_h : (probe.world strength_pos).h = 5/π := by
  have q : strength*(probe.source.A+probe.source.B)/3 = (5/π)^2 := by
    rw [probe_source.1,probe_source.2,strength]
    ring
  change √(strength*(probe.source.A+probe.source.B)/3) = 5/π
  rw [q,sqrt_sq (by positivity)]

theorem probe_clock : probe.source.time (5/π) (π/3) = 2*π/3 ∧
    probe.source.time (5/π) (2*π/3) = 20*π/9 ∧ probe.source.scale (5/π) (2*π/3) = 19/3 := by
  refine ⟨?_,?_,?_⟩
  · rw [Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring
  · rw [Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring
  rw [Fluid.scale,probe_source.1,probe_source.2]
  field_simp
  ring

theorem probe_returns : fringe probe.light.chance (probe.ν*(π/3)) = 499/625 ∧
    fringe probe.matter.chance (probe.m*(2*π/3)) = 577/625 ∧
    fringe probe.light.chance (probe.ν*(2*π/3)) = 247/625 ∧
    fringe probe.matter.chance (probe.m*(20*π/9)) = 601/625 := by
  rw [probe_values.1,probe_values.2.1,probe_values.2.2.1,probe_values.2.2.2,one_mul,one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · rw [fringe,cos_pi_div_three]
    norm_num
  · rw [fringe,show 3/4*(2*π/3) = π/2 by ring,cos_pi_div_two]
    norm_num
  · rw [fringe,show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]
    norm_num
  rw [fringe,show 3/4*(20*π/9) = -(π/3)+2*π by ring,cos_add_two_pi,cos_neg,cos_pi_div_three]
  norm_num

theorem probe_times : probe.lightTime (499/625) = π/3 ∧ probe.matterTime (577/625) = 2*π/3 ∧
    probe.lightTime (247/625) = 2*π/3 := by
  have := pi_pos
  have ν₁ : probe.ν = 1 := rfl
  have m₁ : probe.m = 3/4 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [← probe_returns.1]
    exact probe.reads (by rw [ν₁]; positivity) (by rw [ν₁]; linarith)
  · rw [← probe_returns.2.1]
    exact probe.clocks (by rw [m₁]; positivity) (by rw [m₁]; linarith)
  rw [← probe_returns.2.2.1]
  exact probe.reads (by rw [ν₁]; positivity) (by rw [ν₁]; linarith)

theorem probe_recovers : probe.expansion (499/625) (577/625) = 5/π ∧
    probe.coupling (499/625) (577/625) = strength := by
  have e : probe.expansion (499/625) (577/625) = 5/π := by
    rw [Pair.expansion,probe_times.1,probe_times.2.1,← probe_clock.1]
    exact probe.source.rate_time (by positivity) (by positivity)
  refine ⟨e,?_⟩
  rw [Pair.coupling,e,probe_source.1,probe_source.2,strength]
  ring

theorem probe_predict : probe.predict (499/625) (577/625) (247/625) = 601/625 := by
  rw [Pair.predict,probe_recovers.1,probe_times.2.2,probe_clock.2.1]
  exact probe_returns.2.2.2

/-- With the scale held at one, the second light return would give the
matter return `577/625`. -/
theorem probe_static : fringe probe.matter.chance (probe.m*(2*π/3)) = 577/625 :=
  probe_returns.2.1

/-- In every admissible history, with any coupling, the returns `499/625` and
`577/625` at one event and `247/625` at another force the matter return `601/625`
at the second event. They also fix the coupling, the scale and the curvature. -/
theorem probe_predicts {κ : ℝ} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin}
    {s t : ℝ} (k : 0 < κ) (v : Calibrated T κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    probe.matter.transition (f t) = 601/625 ∧ κ = 75/π^2 ∧ C.a t = 19/3 ∧
    Lovelock.scalar (jet (C.H t) (C.K t)) = 1458/(6859*π^2) := by
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have c₀ : 0 < probe.ν*C.η s := by rw [ν₁,one_mul]; exact l₀
  have c₁ : probe.ν*C.η s ≤ π := by rw [ν₁,one_mul]; exact l₁
  have c₂ : probe.m*C.τ s ≤ π := by rw [m₃]; linarith
  have c₃ : 0 ≤ probe.ν*C.η t := by rw [ν₁,one_mul]; exact b₀
  have c₄ : probe.ν*C.η t ≤ π := by rw [ν₁,one_mul]; exact b₁
  have c := (r.calibrates k v us c₀ c₁ c₂).2.2
  have d := r.forecasts k v us c₀ c₁ c₂ u c₃ c₄
  rw [L,M] at c
  rw [L,M,N,probe_recovers.1,probe_recovers.2,probe_times.2.2] at d
  refine ⟨?_,?_,?_,?_⟩
  · rw [d.1]
    exact probe_predict
  · rw [← c,probe_recovers.2,strength]
  · rw [d.2.1]
    exact probe_clock.2.2
  rw [d.2.2,probe_clock.2.2,probe_values.1,m₃,strength]
  ring

/-- Some admissible history shows those three returns on the stated half cycles. -/
theorem probe_attained : ∃ T : Lovelock.Natural, Calibrated T strength ∧
    ∃ C f g, probe.Coupled T C f g ∧ ∃ s ∈ C.D, ∃ t ∈ C.D,
      0 < C.η s ∧ C.η s ≤ π ∧ C.τ s ≤ 4*π/3 ∧ 0 ≤ C.η t ∧ C.η t ≤ π ∧
      probe.light.transition (g s) = 499/625 ∧ probe.matter.transition (f s) = 577/625 ∧
      probe.light.transition (g t) = 247/625 := by
  have := pi_pos
  obtain ⟨T,v⟩ := exists_calibrated strength_pos
  obtain ⟨f,g,r⟩ := probe.realization strength_pos v Gauge.standard
  have us : π/3 ∈ (Gauge.standard.curve (probe.world strength_pos)).D :=
    mem_Ici.mpr (by positivity)
  have ut : 2*π/3 ∈ (Gauge.standard.curve (probe.world strength_pos)).D :=
    mem_Ici.mpr (by positivity)
  have early : (probe.world strength_pos).proper (π/3) = 2*π/3 := by
    rw [probe.world_time strength_pos,probe_h]
    exact probe_clock.1
  refine ⟨T,v,_,f,g,r,π/3,us,2*π/3,ut,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show (0:ℝ) < π/3
    positivity
  · show π/3 ≤ π
    linarith
  · show (probe.world strength_pos).proper (π/3) ≤ 4*π/3
    rw [early]
    linarith
  · show (0:ℝ) ≤ 2*π/3
    positivity
  · show 2*π/3 ≤ π
    linarith
  · rw [(r.toMotion.probabilities us).2]
    exact probe_returns.1
  · rw [(r.toMotion.probabilities us).1]
    show fringe probe.matter.chance (probe.m*(probe.world strength_pos).proper (π/3)) = _
    rw [early]
    exact probe_returns.2.1
  rw [(r.toMotion.probabilities ut).2]
  exact probe_returns.2.2.1

end
end Theory.EventGeometry.Feedback
