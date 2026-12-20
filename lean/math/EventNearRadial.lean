import math.EventRadialTravel

/-!
# The first two coefficients at the radial ray

Remove the constant radial flight time. The angular advance has
a factor u, and the remaining time has a factor u². Both quotients
have continuous integral formulas up to impact u = 0.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Filter Topology Optics intervalIntegral

variable {G : Exterior} (U : Factor G) (F : Flash G) {u r : ℝ}

def kernel (r : ℝ) := U.weight r / r^2
def depth (s o : ℝ) := ∫ r in s..o, U.kernel r
def linear (u : ℝ) := ∫ r in F.s..F.o, U.kernel r / speed G 1 u r
def quadratic (u : ℝ) := ∫ r in F.s..F.o, U.kernel r / speed G 1 u r / (1+speed G 1 u r)

theorem kernel_cont : ContinuousOn U.kernel (Ioi (√G.h)) :=
  U.weight_cont.div (continuousOn_id.pow 2) (fun _ h => pow_ne_zero _ (radial_pos h).ne')

theorem kernel_pos (p : √G.h < r) : 0 < U.kernel r :=
  div_pos (U.weight_pos p) (sq_pos_of_pos (radial_pos p))

theorem depth_pos : 0 < U.depth F.s F.o := by
  have a : ContinuousOn (fun _ => (0:ℝ)) (Icc F.s F.o) := continuousOn_const
  have k := integral_lt_integral_of_continuousOn_of_le_of_exists_lt F.span a
    (U.kernel_cont.mono (below_arc F.inner))
    (fun _ h => (U.kernel_pos (F.inner.trans h.1)).le)
    ⟨F.s,left_mem_Icc.mpr F.span.le,U.kernel_pos F.inner⟩
  simpa [depth] using k

theorem speed_zero (r : ℝ) : speed G 1 0 r = 1 := by simp [speed,potential]

theorem at_zero : U.linear F 0 = U.depth F.s F.o ∧
    U.quadratic F 0 = U.depth F.s F.o / 2 := by
  simp [linear,quadratic,speed_zero,depth,intervalIntegral.integral_div,one_add_one_eq_two]

theorem deflection (u : ℝ) : U.bend F u = u*U.linear F u := by
  rw [bend,linear,← integral_const_mul]
  apply integral_congr
  intro r _
  simp only [turn,turnRate,kernel]
  ring

theorem excess (a : Valid G u) :
    U.duration F u - U.duration F 0 = u^2*U.quadratic F u := by
  rw [duration,duration,quadratic,← integral_const_mul,← integral_sub
    (((U.time_cont a.clear).mono (below_arc F.inner)).intervalIntegrable_of_Icc F.span.le)
    (((U.time_cont (zero_valid G).clear).mono (below_arc F.inner)).intervalIntegrable_of_Icc F.span.le)]
  apply integral_congr
  rw [uIcc_of_le F.span.le]
  intro r k
  have p := F.inner.trans_le k.1
  have h := radial_pos p
  have l := lapse_pos p
  have z := a.clear.positive p
  have w := a.clear.square p
  rw [potential,one_pow] at w
  simp only [Factor.time,delayRate,speed_zero,kernel]
  have e : r^2 * (1-speed G 1 u r^2) = u^2*G.F (r^2) := by
    rw [w]
    field_simp
    ring
  field_simp
  linear_combination U.weight r * e

theorem smooth (a : Valid G u) :
    ContinuousOn (U.linear F) (Icc 0 u) ∧ ContinuousOn (U.quadratic F) (Icc 0 u) := by
  let B := Icc (0:ℝ) u ×ˢ Icc F.s F.o
  have w : ContinuousOn (fun z : ℝ × ℝ => U.kernel z.2) B :=
    U.kernel_cont.comp continuousOn_snd (fun _ b => F.inner.trans_le b.2.1)
  have x : ContinuousOn (fun z : ℝ × ℝ => z.2^2) B := continuousOn_snd.pow 2
  have z : ∀ y ∈ B, √G.h < y.2 := fun _ b => F.inner.trans_le b.2.1
  have m : ContinuousOn (fun y : ℝ × ℝ => G.F (y.2^2)) B :=
    (show ContinuousOn G.F (Ici G.h) from fun s h =>
      (G.first s h).continuousAt.continuousWithinAt).comp x (fun y b => (inside (z y b)).le)
  have c : ContinuousOn (fun y : ℝ × ℝ => speed G 1 y.1 y.2) B :=
    (continuousOn_const.sub ((continuousOn_fst.pow 2).mul
      (m.div x (fun y b => pow_ne_zero _ (radial_pos (z y b)).ne')))).sqrt
  have p : ∀ y ∈ B, 0 < speed G 1 y.1 y.2 :=
    fun _ b => (a.clear.below b.1.1 b.1.2).positive (z _ b)
  have t := w.div c (fun y b => (p y b).ne')
  exact ⟨integrate_arc (f:=fun k r => U.kernel r / speed G 1 k r) F.span.le a.1 t,
    integrate_arc (f:=fun k r => U.kernel r / speed G 1 k r / (1+speed G 1 k r))
      F.span.le a.1 (t.div (continuousOn_const.add c) (fun y b => (add_pos one_pos (p y b)).ne'))⟩

end
end Theory.EventGeometry.Spherical.Radial.Factor
