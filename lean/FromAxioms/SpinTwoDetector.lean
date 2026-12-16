import FromAxioms.FrameDetector

/-!
# Universal spin-two coupling from three probabilities per collision

Contract a straight-line stress current twice with the polarization.
Its Fourier response is the vector current integral with one extra
momentum contraction. Compare the soft limits at just three frame
settings, with arbitrary regular backgrounds. No comparison of
complex amplitudes is an input.
-/
namespace FromAxioms.SpinTwoDetector
open Filter Topology HigherSpin TransitionMeter ModelOperations
noncomputable section

structure Collision where
  A : ℝ
  B : ℝ
  k : ℝ
  angle : ℝ
  posA : 0 < A
  posB : 0 < B
  moving : k ≠ 0
  deflect : Real.sin angle ≠ 0
  background : RayEmission.Frame → ℝ → ℂ
  regular : ∀ L, ContinuousAt (background L) 0

variable (C : Collision) (g h : ℂ)

def beam : RayEmission.Beam (Fin 4) where
  p := momenta C.A C.B C.k C.angle
  real := by
    intro i
    change (mink (momenta C.A C.B C.k C.angle i) qUp).im = 0
    fin_cases i <;> simp [momenta,mink_pA_q,mink_pB_q,mink_pA'_q,mink_pB'_q]
  away := momenta_q_ne_zero _ _ _ _ C.posA C.posB
  background := C.background
  regular := C.regular

def factor (a : ℂ) := soft 2 (weights g h) (beam C).p qUp (pol + a • qUp)

def signal (a : ℝ) :=
  let L := Gauge.shiftFrame a 0
  RayEmission.signal (beam C) (fun i => weights g h i * mink (Gauge.act L ((beam C).p i)) pol) L

theorem amplitude (a : ℝ) : Tendsto (signal C g h a) (𝓝[>] 0) (𝓝 (factor C g h a)) := by
  let L := Gauge.shiftFrame a 0
  let p := fun i => Gauge.act L ((beam C).p i)
  let w := fun i => weights g h i * mink (p i) pol
  have he : factor C g h a = soft 1 w p Gauge.qC Gauge.pol := by
    have eq := Gauge.shifted_frame_eq_shifted_pol (soft 2 (weights g h))
      (Gauge.soft_covariant 2 _) a 0 (beam C).p
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at eq
    apply eq.symm.trans
    change soft 2 (weights g h) p Gauge.qC Gauge.pol = _
    simp only [w,soft,pow_one,pow_two,mul_assoc,show pol = Gauge.pol from rfl]
  have eq := Gauge.shifted_frame_eq_shifted_pol (soft 1 w) (Gauge.soft_covariant 1 w)
    a 0 (beam C).p
  rw [he]
  exact eq.symm ▸ RayEmission.factor (beam C) w a 0

def change := 2 * (C.k:ℂ) * (phase C.angle - 1) * (g-h)

theorem linear (a : ℂ) : factor C g h a = factor C g h 0 + a * change C g h := by
  have hh := shift_sum 2 (weights g h)
    (fun i => mink (momenta C.A C.B C.k C.angle i) pol)
    (fun i => mink (momenta C.A C.B C.k C.angle i) qUp)
    (momenta_q_ne_zero _ _ _ _ C.posA C.posB) a
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    collision_sum,collision_sum] at hh
  simp only [factor,zero_smul,add_zero,soft,mink_add_smul,show (beam C).p =
    momenta C.A C.B C.k C.angle by rfl]
  norm_num [Nat.choose] at hh
  unfold change
  linear_combination hh

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)

def probability (a ω : ℝ) := D.test (D.prepare (signal C g h a ω))

theorem limit (a : ℝ) : Tendsto (probability C g h D a) (𝓝[>] 0)
    (𝓝 (click (factor C g h 0 + (a:ℂ) * change C g h))) := by
  rw [← linear]
  unfold probability
  simpa only [D.born,Function.comp_def] using
    (TransitionMeter.continuous.tendsto _).comp (amplitude C g h a)

def agrees := ∀ a : ℝ, a = 1 ∨ a = -1 →
    Tendsto (fun ω => probability C g h D a ω - probability C g h D 0 ω) (𝓝[>] 0) (𝓝 0)

theorem universal : agrees C g h D ↔ g = h := by
  have cmp (a : ℝ) : Tendsto
      (fun ω => probability C g h D a ω - probability C g h D 0 ω) (𝓝[>] 0)
      (𝓝 (click (factor C g h 0 + (a:ℂ) * change C g h) - click (factor C g h 0))) := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      (limit C g h D a).sub (limit C g h D 0)
  constructor
  · intro ha
    have eq (a : ℝ) (h₀ : a = 1 ∨ a = -1) :
        ‖factor C g h 0 + (a:ℂ) * change C g h‖^2 = ‖factor C g h 0‖^2 :=
      (TransitionMeter.same _ _).mp (sub_eq_zero.mp (tendsto_nhds_unique (cmp a) (ha a h₀)))
    have hp := eq 1 (Or.inl rfl)
    have hm := eq (-1) (Or.inr rfl)
    simp only [Complex.ofReal_one,Complex.ofReal_neg,neg_one_mul,one_mul,← sub_eq_add_neg] at hp hm
    have e := parallelogram_law_with_norm ℂ (factor C g h 0) (change C g h)
    rw [hp,hm] at e
    have hz : change C g h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr C.moving))
        (sub_ne_zero.mpr (phase_ne_one _ C.deflect))))
  · rintro rfl a _
    simpa only [change,sub_self,mul_zero,add_zero] using cmp a

end
end FromAxioms.SpinTwoDetector
