import math.EventFeedbackHistory

/-!
# The clock equations do not prescribe the observed phases

Allow arbitrary differentiable spin histories. Derive their
values from the instantaneous gaps, initial spins and lapse.
The same solution is unique for every initial relative phase.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

structure Schrodinger (C : History) (s : Spin) (E : ℝ → ℝ) (f : ℝ → Spin) : Prop where
  initial : f 0 = s
  ground : ∀ t ∈ C.D, HasDerivAt (fun v => (f v).ground) 0 t
  excited : ∀ t ∈ C.D, HasDerivAt (fun v => (f v).excited)
    (-Complex.I*C.N t*(E t*(f t).excited)) t

namespace Schrodinger
variable {C : History} {s : Spin} {E θ : ℝ → ℝ} {f : ℝ → Spin}

theorem constant {g : ℝ → ℂ} (d : ∀ t ∈ C.D, HasDerivAt g 0 t) {t : ℝ} (u : t ∈ C.D) :
    g t = g 0 := by
  have j := C.interval.norm_image_sub_le_of_norm_deriv_le
    (fun i v => (d i v).differentiableAt)
    (fun i v => le_of_eq ((congrArg norm (d i v).deriv).trans norm_zero)) C.launch u
  simpa [sub_eq_zero] using j

theorem component (r : Schrodinger C s E f)
    (z : θ 0 = 0) (p : ∀ t ∈ C.D, HasDerivAt θ (C.N t*E t) t)
    {t : ℝ} (u : t ∈ C.D) :
    (f t).excited = phase (θ t)*s.excited := by
  have d (i) (v : i ∈ C.D) :
      HasDerivAt (fun j => phase (-θ j)*(f j).excited) 0 i := by
    apply ((phase_rate (p i v).neg).mul (r.excited i v)).congr_deriv
    simp only [Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  have h := constant d u
  have g : phase 0 = 1 := by simp [phase]
  simp only [z,neg_zero,r.initial,g,one_mul] at h
  rw [← h,← mul_assoc,← phase_sum,add_neg_cancel,g,one_mul]

theorem unique (r : Schrodinger C s E f)
    (z : θ 0 = 0) (p : ∀ t ∈ C.D, HasDerivAt θ (C.N t*E t) t)
    {t : ℝ} (u : t ∈ C.D) : f t = s.turn (θ t) := by
  have g : (f t).ground = s.ground := by
    simpa only [r.initial] using constant r.ground u
  have e := r.component z p u
  cases h : f t
  simp_all only [Spin.turn]

theorem exists_path (C : History) (s : Spin) (E : ℝ → ℝ)
    (z : θ 0 = 0) (p : ∀ t ∈ C.D, HasDerivAt θ (C.N t*E t) t) :
    Schrodinger C s E (fun t => s.turn (θ t)) := by
  exact ⟨by rw [z,s.initial],fun i u => (s.equations (p i u)).1,
    fun i u => (s.equations (p i u)).2⟩

end Schrodinger

namespace Pair
variable (P : Pair) (C : History)

def slow (t : ℝ) := P.m*C.τ t
def wave (t : ℝ) := P.ν*C.η t

theorem rest_phase {t : ℝ} (u : t ∈ C.D) :
    HasDerivAt (P.slow C) (C.N t*P.m) t := by
  apply ((C.proper t u).const_mul P.m).congr_deriv
  ring

theorem wave_phase {t : ℝ} (u : t ∈ C.D) :
    HasDerivAt (P.wave C) (C.N t*(P.ν/C.a t)) t := by
  apply ((C.light t u).const_mul P.ν).congr_deriv
  ring

structure Motion (P : Pair) (C : History) (f g : ℝ → Spin) : Prop where
  matter : Schrodinger C P.matter (fun _ => P.m) f
  light : Schrodinger C P.light (fun t => P.ν/C.a t) g

theorem realizes : P.Motion C (fun t => P.matter.turn (P.slow C t))
    (fun t => P.light.turn (P.wave C t)) :=
  ⟨Schrodinger.exists_path _ _ _ (by simp [slow,C.proper0]) (fun _ u => P.rest_phase C u),
   Schrodinger.exists_path _ _ _ (by simp [wave,C.light0]) (fun _ u => P.wave_phase C u)⟩

variable {P : Pair} {C : History} {f g : ℝ → Spin} (r : P.Motion C f g)
include r

theorem Motion.values {t : ℝ} (u : t ∈ C.D) :
    f t = P.matter.turn (P.slow C t) ∧ g t = P.light.turn (P.wave C t) :=
  ⟨r.matter.unique (θ:=P.slow C) (by simp [slow,C.proper0]) (fun _ a => P.rest_phase C a) u,
   r.light.unique (θ:=P.wave C) (by simp [wave,C.light0]) (fun _ a => P.wave_phase C a) u⟩

theorem Motion.populations {t : ℝ} (u : t ∈ C.D) :
    (f t).chance = P.matter.chance ∧ (g t).chance = P.light.chance := by
  rw [(r.values u).1,(r.values u).2,Spin.same,Spin.same]
  exact ⟨rfl,rfl⟩

theorem Motion.probabilities {t : ℝ} (u : t ∈ C.D) :
    P.matter.transition (f t) = fringe P.matter.chance (P.m*C.τ t) ∧
    P.light.transition (g t) = fringe P.light.chance (P.ν*C.η t) := by
  rw [(r.values u).1,(r.values u).2,Spin.born,Spin.born]
  exact ⟨rfl,rfl⟩

end Pair

end
end Theory.EventGeometry.Feedback
