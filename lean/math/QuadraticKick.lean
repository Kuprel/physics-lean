import math.QuadraticRescale
import math.SqueezePulse

/-!
# A calibrated pulse at zero free velocity

If every component follows the derivative of a common smooth step,
the frozen packet problem is exactly a reparametrized Stone orbit.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies WordOperators Galerkin
open PacketFamily (Act Stationary)
open Squeezing (ramp ramp_off ramp_smooth)
open scoped InnerProductSpace ContDiff

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {t : ℂ} {x : I → H} {f : Prep I → K} {α : Act I}
  (m : Model t x f) (j : Smear I) (u : ℝ)

def Smear.kick : Pulse I where
  n := j.n
  legs := j.legs
  profile := ⟨fun r i => Complex.ofReal (deriv (ramp u) r) * j.amplitude i, by
    constructor
    · exact contDiff_pi.mpr fun _ =>
        (Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.mp
        (ramp_smooth u)).2).mul contDiff_const
    apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1))
    intro r a
    simp only [Set.mem_Icc,not_and_or,not_le] at a
    funext i
    simp [ramp_off u a]⟩

theorem Smear.support : CompactDrive.Covers (j.kick u).profile 2 := by
  intro r hr
  have a : r < 0 ∨ 1 < r := by
    rcases le_abs.mp hr with h|h
    · right; linarith
    left; linarith
  funext i
  change Fin j.n at i
  change Complex.ofReal (deriv (ramp u) r) * j.amplitude i = 0
  rw [ramp_off u a,Complex.ofReal_zero,zero_mul]

theorem Model.orbit (p : Prep I) (y : K) (r : ℝ) :
    HasDerivAt (fun s => ⟪(m.rotation j).U s y,f p⟫_ℂ)
      (Complex.I * ⟪(m.rotation j).U r y,insertions j.legs j.amplitude t x f p⟫_ℂ) r := by
  let F := m.rotation j
  let z := insertions j.legs j.amplitude t x f p
  have d : HasDerivAt (fun s => F.U s (f p)) (-Complex.I • F.U (-r) z) (-r) := by
    simpa only [add_zero,map_smul] using Stone.translate F (m.rate j p) (-r)
  have e : HasDerivAt (fun s => F.U (-s) (f p)) (Complex.I • F.U (-r) z) r := by
    simpa only [Function.comp_def,one_smul,neg_smul,neg_neg] using
      d.scomp r (hasDerivAt_id' r).neg
  have q (s : ℝ) (w : K) : ⟪F.U s y,w⟫_ℂ = ⟪y,F.U (-s) w⟫_ℂ :=
    HamiltonianDictionary.paired F s y w
  change HasDerivAt (fun s => ⟪F.U s y,f p⟫_ℂ) (Complex.I * ⟪F.U r y,z⟫_ℂ) r
  simp only [q]
  simpa only [inner_smul_right,inner_zero_left,zero_add,add_zero] using
    (hasDerivAt_const r y).inner ℂ e

variable [CompleteSpace H] (h : Stationary α x)

theorem Model.kick_trace (y : K) :
    Weak (m.test ((j.kick u).slow h 0)) (fun r => (m.rotation j).U (ramp u r) y) := by
  apply (m.weak_iff _).mpr
  intro p r
  have d := (m.orbit j p y (ramp u r)).scomp r
    (((ramp_smooth u).differentiable (by simp)) r).hasDerivAt
  have a : ((j.kick u).slow h 0).legs r = j.legs := by
    funext i k
    simp [Pulse.slow,Pulse.path,Smear.kick,α.zero]
  rw [a]
  change HasDerivAt _ (Complex.I * ⟪_,insertions j.legs (fun i =>
    Complex.ofReal (deriv (ramp u) r) * j.amplitude i) _ _ _ _⟫_ℂ) _
  rw [real_scale,inner_smul_right,mul_left_comm,← Complex.real_smul]
  exact d

theorem Model.frozen (y : K) :
    m.propagator ((j.kick u).slow h 0) (-2) 2 y = (m.rotation j).U u y := by
  have b : Bounded (fun r => (m.rotation j).U (ramp u r) y) :=
    ⟨‖y‖,norm_nonneg _,fun r => ((m.rotation j).U _).norm_map y |>.le⟩
  have a : (m.rotation j).U (ramp u (-2)) y = y := by
    rw [ramp,Real.smoothTransition.zero_of_nonpos (by norm_num),mul_zero,(m.rotation j).zero]
  have e := congrFun ((m.system _).identify (-2) (m.kick_trace j u h y) b a) 2
  rw [ramp,Real.smoothTransition.one_of_one_le (by norm_num),mul_one] at e
  exact e.symm

end
end Theory.QuadraticWords
