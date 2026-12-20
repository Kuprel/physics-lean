import math.EventFeedbackCoupled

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

/-- The phase in `[0, π]` at which population `p` returns with probability `L`. -/
def unfringe (p L : ℝ) := arccos (1-(1-L)/(2*p*(1-p)))

theorem unfringe_fringe {p z : ℝ} (h : p ∈ Ioo (0:ℝ) 1) (z₀ : 0 ≤ z) (z₁ : z ≤ π) :
    unfringe p (fringe p z) = z := by
  have c : 2*p*(1-p) ≠ 0 := (mul_pos (mul_pos two_pos h.1) (sub_pos.mpr h.2)).ne'
  rw [unfringe,fringe,sub_sub_cancel,mul_div_cancel_left₀ _ c,sub_sub_cancel]
  exact arccos_cos z₀ z₁

namespace Fluid
variable (F : Fluid)

/-- Proper time along the light clock when the initial expansion rate is `h`. -/
def time (h x : ℝ) := x + h*x^2/2 + h^2*F.A*x^3/(12*(F.A+F.B))

/-- The scale along the light clock when the initial expansion rate is `h`. -/
def scale (h x : ℝ) := 1 + h*x + h^2*F.A*x^2/(4*(F.A+F.B))

/-- The initial expansion rate recovered from a light time `x` and a proper time `τ`. -/
def rate (x τ : ℝ) := 2*(τ-x)/(x^2/2 + √(x^4/4 + F.A*x^3*(τ-x)/(3*(F.A+F.B))))

theorem rate_time {h x : ℝ} (p : 0 < h) (q : 0 < x) : F.rate x (F.time h x) = h := by
  have a := F.dust
  have b := F.radiation
  have s : x^4/4 + F.A*x^3*(F.time h x-x)/(3*(F.A+F.B)) =
      (x^2/2 + F.A*x^3*h/(6*(F.A+F.B)))^2 := by
    unfold time
    field_simp
    ring
  rw [rate,s,sqrt_sq (by positivity),div_eq_iff (by positivity)]
  unfold time
  field_simp
  ring

end Fluid

namespace World
variable (W : World)

theorem proper_time (x : ℝ) : W.proper x = W.F.time W.h x := by
  have a := W.F.dust
  have b := W.F.radiation
  rw [proper,Fluid.time,W.h_sq]
  field_simp
  ring

theorem size_scale (x : ℝ) : W.size x = W.F.scale W.h x := by
  have a := W.F.dust
  have b := W.F.radiation
  rw [size,Fluid.scale,W.h_sq]
  field_simp
  ring

theorem coupling : 3*W.h^2/(W.F.A+W.F.B) = W.κ := by
  have a := W.F.dust
  have b := W.F.radiation
  rw [W.h_sq]
  field_simp

end World

namespace Pair
variable (P : Pair)

/-- The light phase divided by the light gap, read from one light return. -/
def lightTime (L : ℝ) := unfringe P.light.chance L/P.ν

/-- The matter phase divided by the rest gap, read from one matter return. -/
def matterTime (M : ℝ) := unfringe P.matter.chance M/P.m

theorem reads {x : ℝ} (b₀ : 0 ≤ P.ν*x) (b₁ : P.ν*x ≤ π) :
    P.lightTime (fringe P.light.chance (P.ν*x)) = x := by
  rw [lightTime,unfringe_fringe P.visible b₀ b₁,mul_div_cancel_left₀ _ P.mode.ne']

theorem clocks {x : ℝ} (b₀ : 0 ≤ P.m*x) (b₁ : P.m*x ≤ π) :
    P.matterTime (fringe P.matter.chance (P.m*x)) = x := by
  rw [matterTime,unfringe_fringe P.mixing b₀ b₁,mul_div_cancel_left₀ _ P.mass.ne']

/-- The matter return forecast from one light return when the coupling is known. -/
def forecast {κ : ℝ} (k : 0 < κ) (L : ℝ) :=
  fringe P.matter.chance (P.m*(P.world k).proper (P.lightTime L))

/-- The initial expansion rate recovered from a light return and a matter
return at one event. -/
def expansion (L M : ℝ) := P.source.rate (P.lightTime L) (P.matterTime M)

/-- The coupling recovered from the same two returns. -/
def coupling (L M : ℝ) := 3*P.expansion L M^2/(P.source.A+P.source.B)

/-- The matter return at a second event forecast from three returns. -/
def predict (L M N : ℝ) :=
  fringe P.matter.chance (P.m*P.source.time (P.expansion L M) (P.lightTime N))

theorem world_time {κ : ℝ} (k : 0 < κ) (x : ℝ) :
    (P.world k).proper x = P.source.time (P.world k).h x :=
  (P.world k).proper_time x

theorem world_scale {κ : ℝ} (k : 0 < κ) (x : ℝ) :
    (P.world k).size x = P.source.scale (P.world k).h x :=
  (P.world k).size_scale x

variable {P : Pair} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin} {κ s t : ℝ}

/-- One light return on the first half cycle gives the light time, proper
time, scale and curvature in every coupled history. -/
theorem Coupled.readout (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (u : t ∈ C.D) (b₀ : 0 ≤ P.ν*C.η t) (b₁ : P.ν*C.η t ≤ π) :
    P.lightTime (P.light.transition (g t)) = C.η t ∧
    C.τ t = (P.world k).proper (P.lightTime (P.light.transition (g t))) ∧
    C.a t = (P.world k).size (P.lightTime (P.light.transition (g t))) ∧
    Lovelock.scalar (jet (C.H t) (C.K t)) =
      κ*P.m*P.matter.chance/(P.world k).size (P.lightTime (P.light.transition (g t)))^3 := by
  have e : P.lightTime (P.light.transition (g t)) = C.η t := by
    rw [(r.toMotion.probabilities u).2]
    exact P.reads b₀ b₁
  have F := r.field k v
  refine ⟨e,?_,?_,?_⟩
  · rw [e]
    exact F.1.elapsed u
  · rw [e]
    exact F.1.scale u
  rw [(r.curvature k v u).1,e,F.1.scale u]

/-- The held-out matter return equals the forecast from the light return. -/
theorem Coupled.predicts (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (u : t ∈ C.D) (b₀ : 0 ≤ P.ν*C.η t) (b₁ : P.ν*C.η t ≤ π) :
    P.matter.transition (f t) = P.forecast k (P.light.transition (g t)) := by
  rw [(r.toMotion.probabilities u).1,forecast,← (r.readout k v u b₀ b₁).2.1]

/-- Both returns at one event, each on its first half cycle, fix the
expansion rate and the coupling. -/
theorem Coupled.calibrates (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (u : s ∈ C.D) (l₀ : 0 < P.ν*C.η s) (l₁ : P.ν*C.η s ≤ π) (m₁ : P.m*C.τ s ≤ π) :
    P.matterTime (P.matter.transition (f s)) = C.τ s ∧
    P.expansion (P.light.transition (g s)) (P.matter.transition (f s)) = (P.world k).h ∧
    P.coupling (P.light.transition (g s)) (P.matter.transition (f s)) = κ := by
  have F := r.field k v
  have x : 0 < C.η s := pos_of_mul_pos_right l₀ P.mode.le
  have y : 0 < C.τ s := by
    rw [F.1.elapsed u]
    exact x.trans ((P.world k).longer x)
  have e : P.matterTime (P.matter.transition (f s)) = C.τ s := by
    rw [(r.toMotion.probabilities u).1]
    exact P.clocks (mul_pos P.mass y).le m₁
  have h : P.expansion (P.light.transition (g s)) (P.matter.transition (f s)) =
      (P.world k).h := by
    rw [expansion,(r.readout k v u l₀.le l₁).1,e,F.1.elapsed u,P.world_time k]
    exact P.source.rate_time (P.world k).h_pos x
  refine ⟨e,h,?_⟩
  rw [coupling,h]
  exact (P.world k).coupling

/-- Three returns predict the fourth, with no time label and no coupling
supplied. The scale and curvature at the second event follow too. -/
theorem Coupled.forecasts (r : P.Coupled T C f g) (k : 0 < κ) (v : Calibrated T κ)
    (us : s ∈ C.D) (l₀ : 0 < P.ν*C.η s) (l₁ : P.ν*C.η s ≤ π) (m₁ : P.m*C.τ s ≤ π)
    (u : t ∈ C.D) (b₀ : 0 ≤ P.ν*C.η t) (b₁ : P.ν*C.η t ≤ π) :
    P.matter.transition (f t) = P.predict (P.light.transition (g s))
      (P.matter.transition (f s)) (P.light.transition (g t)) ∧
    C.a t = P.source.scale (P.expansion (P.light.transition (g s)) (P.matter.transition (f s)))
      (P.lightTime (P.light.transition (g t))) ∧
    Lovelock.scalar (jet (C.H t) (C.K t)) =
      P.coupling (P.light.transition (g s)) (P.matter.transition (f s))*P.m*P.matter.chance/
        P.source.scale (P.expansion (P.light.transition (g s)) (P.matter.transition (f s)))
          (P.lightTime (P.light.transition (g t)))^3 := by
  have c := r.calibrates k v us l₀ l₁ m₁
  have d := r.readout k v u b₀ b₁
  rw [predict,c.2.1,c.2.2,← P.world_scale k,← P.world_time k]
  refine ⟨?_,d.2.2.1,d.2.2.2⟩
  rw [(r.toMotion.probabilities u).1,d.2.1]

end Pair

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
