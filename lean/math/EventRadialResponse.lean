import math.EventNearRadial
import math.EventOffsetLimit

/-!
# The response of an almost aligned receiving orbit

The measured gate phases telescope to an affine function of the
unknown angular offset minus an arrival delay. Its linear and
quadratic terms have different origins. The former comes from the
photon sphere and the latter from a radial integral.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Filter Topology Optics

variable {G : Exterior} (U : Factor G) (F : Flash G)

def ray (x : ℝ) := (U.counter F).impact x
def waitTime (x : ℝ) := (U.counter F).arrival x - U.duration F 0
def delayScale (x : ℝ) :=
  U.linear F (U.ray F x) + F.ω * U.ray F x * U.quadratic F (U.ray F x)

theorem small_scale : Tendsto (U.delayScale F) (𝓝[>] 0) (𝓝 (U.depth F.s F.o)) ∧
    Tendsto (fun x => U.quadratic F (U.ray F x)) (𝓝[>] 0) (𝓝 (U.depth F.s F.o / 2)) := by
  obtain ⟨u,p,e⟩ := exists_between (limit_pos G)
  have l : Tendsto (U.ray F) (𝓝[>] 0) (𝓝 0) := (U.counter F).impact_small
  have t : Tendsto (U.ray F) (𝓝[>] 0) (𝓝[Icc 0 u] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨l,?_⟩
    filter_upwards [eventually_mem_nhdsWithin,l.eventually (gt_mem_nhds p)] with x h k
    exact ⟨((U.counter F).valid (show 0 < x from h).le).1,k.le⟩
  obtain ⟨a,b⟩ := U.smooth F (u:=u) ⟨p.le,e⟩
  have A := (a 0 ⟨le_rfl,p.le⟩).tendsto.comp t
  have B := (b 0 ⟨le_rfl,p.le⟩).tendsto.comp t
  rw [(U.at_zero F).1] at A
  rw [(U.at_zero F).2] at B
  refine ⟨?_,B⟩
  unfold delayScale
  simpa only [mul_zero,zero_mul,add_zero,Function.comp_def] using
    A.add ((l.const_mul F.ω).mul B)

theorem offset_eq {x : ℝ} (p : 0 < x) : x = U.ray F x * U.delayScale F x := by
  have k : Valid G (U.ray F x) := (U.counter F).valid p.le
  have b : U.bend F (U.ray F x) - (-F.ω)*(U.duration F (U.ray F x)-U.duration F 0) =
      x := (U.counter F).solves p.le
  rw [U.excess F k,U.deflection] at b
  conv_lhs => rw [← b]
  unfold delayScale
  ring

theorem delay_limit : Tendsto (fun x => U.waitTime F x / x^2) (𝓝[>] 0)
    (𝓝 (1/(2*U.depth F.s F.o))) := by
  have n := U.depth_pos F
  have k := U.small_scale F
  have b := k.2.div (k.1.pow 2) (pow_ne_zero _ n.ne')
  rw [show U.depth F.s F.o / 2 / U.depth F.s F.o^2 = 1/(2*U.depth F.s F.o)
    by field_simp] at b
  apply b.congr'
  filter_upwards [eventually_mem_nhdsWithin] with x h
  have p : 0 < x := h
  have a : 0 < U.ray F x := (U.counter F).impact_pos p
  have w : U.waitTime F x = U.ray F x ^ 2 * U.quadratic F (U.ray F x) :=
    U.excess F ((U.counter F).valid p.le)
  rw [w]
  conv_rhs => arg 2; rw [U.offset_eq F p,mul_pow]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 a.ne')).symm

end
end Theory.EventGeometry.Spherical.Radial.Factor
