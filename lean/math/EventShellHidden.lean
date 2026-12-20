import math.EventShellOrbit

/-!
# An interval of areas for exactly Schwarzschild observations

Allowing an independent radial factor changes the answer even with
the dominant inequalities. Entire outgoing arrival records from
sources at or above 11/4, all the circular probe histories and
every angular threshold outside radius 3 can agree exactly.
-/
namespace Theory.EventGeometry.Spherical.Radial.Shell
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

variable {R : ℝ} (h : Layer.Allowed R) (F : Flash vacuum) (w : 11/4 ≤ F.s)

theorem arrivals :
    let U := factor R h
    let B := copy h F w
    (U.co B).arrival = F.co.arrival ∧ (U.counter B).arrival = F.counter.arrival ∧
    U.withMotion B = F.withMotion ∧ U.against B = F.against := by
  let U := factor R h
  let B := copy h F w
  have e := shared h
  have z : B.orbit = F.orbit := e.site F.above B.above
  have r : B.ω = F.ω := congrArg Site.spin z
  have c : B.clock = F.clock := by
    rw [Flash.clock,Flash.clock,← (profile R h).site_q B.above,← vacuum.site_q F.above]
    exact congrArg (fun S : Site => √S.q) z
  have k : Optics.limit (profile R h) = Optics.limit vacuum := by
    rw [Optics.limit,Optics.limit,e.photon,(e.data _ le_rfl).2.1]
  obtain ⟨a,t⟩ := integrals h F w
  have g := same_arrivals F.co (U.co B) k a t r
  have j := same_arrivals F.counter (U.counter B) k a t (congrArg Neg.neg r)
  refine ⟨g,j,?_,?_⟩
  · funext d n
    change U.withMotion B d n = _
    rw [Factor.withMotion,Flash.withMotion,c,Receiver.gap,Receiver.gap,g]
  · funext d n
    change U.against B d n = _
    rw [Factor.against,Flash.against,c,Receiver.gap,Receiver.gap,j]

theorem ambiguity :
    (factor R h).Dominant ∧ (profile R h).area = 4*π*R^2 ∧
    (R < 2 → 0 < (factor R h).density (21/8)) ∧
    (∀ x > vacuum.p, ∀ O : Observer, (factor R h).receives x O = vacuum.Pass x O) ∧
    ∀ (L : Flash vacuum) (k : 11/4 ≤ L.s),
      let U := factor R h
      let B := copy h L k
      (∀ Q t, Full.sample ((U.site B (scaled h L k)).experiment Q) t =
        Full.sample (L.orbit.experiment Q) t) ∧
      (U.co B).arrival = L.co.arrival ∧ (U.counter B).arrival = L.counter.arrival ∧
      U.withMotion B = L.withMotion ∧ U.against B = L.against :=
  ⟨dominant h,rfl,in_shell h,all_directions h,fun L k => ⟨all_times h L k,arrivals h L k⟩⟩

theorem ratio :
    (profile (39/20) (by constructor <;> norm_num)).area = (1521/1600)*vacuum.area := by
  change 4*π*(39/20)^2 = (1521/1600)*(4*π*4)
  ring

theorem all_fractions {c : ℝ} (a : 1521/1600 ≤ c) (b : c ≤ 1) :
    ∃ (r : ℝ) (p : Layer.Allowed r), (profile r p).area = c*vacuum.area := by
  have v : 0 ≤ c := by linarith only [a]
  have l : 39/20 ≤ 2*√c := by
    rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 2),le_sqrt (by norm_num) v]
    linarith only [a]
  have u : 2*√c ≤ 2 := by linarith only [sqrt_le_one.mpr b]
  refine ⟨2*√c,⟨l,u⟩,?_⟩
  change 4*π*(2*√c)^2 = c*(4*π*4)
  rw [mul_pow,sq_sqrt v]
  ring

end
end Theory.EventGeometry.Spherical.Radial.Shell
