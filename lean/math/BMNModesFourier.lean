import math.BMNModesKernel

/-!
# Combining phases before integrating over the circle
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Sphere Finset

theorem swap_sum (S : Band) (f : Link → ℝ) :
    (∑ q ∈ S ×ˢ S, f q.swap) = ∑ q ∈ S ×ˢ S, f q := by
  rw [sum_product,sum_product,sum_comm]
  rfl

def factor (p : Packet) (g : ℝ) (q r : Link) :=
  p.amplitude q.1 * p.amplitude q.2 * p.amplitude r.1 * p.amplitude r.2 * coupling g q r

def tone (p : Packet) (g t σ : ℝ) (q r : Link) :=
  factor p g q r * cos (contrast p g t σ q + contrast p g t σ r)

theorem two_phases (p : Packet) (g t σ : ℝ) (q r : Link) :
    tone p g t σ q r + tone p g t σ q.swap r =
      2*(interference p g t σ q * interference p g t σ r * coupling g q r) := by
  have a : contrast p g t σ q.swap = -contrast p g t σ q := (neg_sub _ _).symm
  have e : factor p g q.swap r = factor p g q r := by
    rw [factor,coupling_flip]
    simp only [Prod.fst_swap,Prod.snd_swap,factor]
    ring
  rw [tone,tone,a,e,cos_add,cos_add,cos_neg,sin_neg]
  unfold factor interference
  ring

theorem local_tones (S : Band) (p : Packet) (g t σ : ℝ) :
    quartic (alongString S p g t σ) g =
    ∑ q ∈ S ×ˢ S, ∑ r ∈ S ×ˢ S, tone p g t σ q r := by
  rw [local_four]
  let f := fun q => ∑ r ∈ S ×ˢ S, tone p g t σ q r
  have e := swap_sum S f
  have a : (∑ q ∈ S ×ˢ S, f q) + (∑ q ∈ S ×ˢ S, f q.swap) =
      2*(∑ q ∈ S ×ˢ S, ∑ r ∈ S ×ˢ S,
        interference p g t σ q * interference p g t σ r * coupling g q r) := by
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro q _
    unfold f
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun r _ => two_phases p g t σ q r
  rw [e] at a
  unfold f at a
  linarith

def mismatch (q r : Link) := (q.2-q.1)+(r.2-r.1)

theorem split_phase (p : Packet) (g t σ : ℝ) (q r : Link) :
    contrast p g t σ q + contrast p g t σ r =
      (mismatch q r:ℝ)*σ + (contrast p g t 0 q + contrast p g t 0 r) := by
  unfold contrast angleAt mismatch
  push_cast
  ring

end
end Theory.PlaneWave.Modes
