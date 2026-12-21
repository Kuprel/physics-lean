import checks.CheckGapGenerator
import math.ChargeBox
import math.SchwartzMoves

/-!
# A smooth local charge with a prescribed time shift
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay TraceHeat WilsonTime Metric
open scoped ContDiff
variable {d R s : ℝ} {n : ℕ}

def pulse (s : ℝ) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
    (SchwartzMoves.move s (probe 0 0))

theorem pulse_apply (s t : ℝ) : pulse s t = (probe (0:ℝ) 0 (t-s) : ℂ) := rfl

theorem pulse_time (s : ℝ) : tsupport (pulse s) ⊆ closedBall s 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x u
  change pulse s x ≠ 0 at u
  rw [pulse_apply,Ne,Complex.ofReal_eq_zero] at u
  have e := TraceHeat.close u
  rw [mem_closedBall,dist_eq_norm]
  simpa [dist_zero_right] using e.le

theorem pulse_integral (s : ℝ) : (∫ t, pulse s t) = 1 := by
  simp_rw [pulse_apply]
  rw [integral_complex_ofReal,integral_sub_right_eq_self,TraceHeat.mass_one,Complex.ofReal_one]

theorem norm_split (x : Spacetime) : ‖x‖^2 = ‖spatial x‖^2 + |time x|^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_castSucc]
  rfl

theorem coord_bounds (x : Spacetime) : ‖spatial x‖ ≤ ‖x‖ ∧ |time x| ≤ ‖x‖ := by
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_split]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact PiLp.norm_apply_le x timeAxis

theorem region_ball (p : 0 < d) : region d ⊆ closedBall 0 (3*d) := by
  intro x u
  have b : |time x| ≤ d := by linarith only [u 0,abs_nonneg (x (0:Fin 3).castSucc)]
  have j : ‖spatial x‖ ≤ 2*d := norm_three (fun i => by
    change |x i.castSucc| ≤ d
    linarith only [u i,abs_nonneg (time x)])
  rw [mem_closedBall,dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_split]
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) b 2,
    pow_le_pow_left₀ (norm_nonneg _) j 2,sq_nonneg d]

def profile (s l r : ℝ) (x : Spacetime) := cutoff l r (spatial x) * pulse s (time x)

theorem profile_smooth (s l r : ℝ) : ContDiff ℝ ∞ (profile s l r) := by
  let L : Spacetime →ₗ[ℝ] Space := ⟨⟨spatial,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact ((cutoff l r).smooth ⊤ |>.comp L.toContinuousLinearMap.contDiff).mul
    (((pulse s).smooth ⊤).comp (EuclideanSpace.proj timeAxis : Spacetime →L[ℝ] ℝ).contDiff)

theorem profile_support {l r : ℝ} (a : |l| ≤ d) (b : |r| ≤ d)
    (u : |s| ≤ R) : tsupport (profile s l r) ⊆ region (d+R+3) := by
  intro x e i
  have ht : time x ∈ tsupport (pulse s) :=
    tsupport_comp_subset_preimage (pulse s) (show Continuous time by unfold time; fun_prop)
      (tsupport_mul_subset_right (f := (cutoff l r) ∘ spatial) (g := (pulse s) ∘ time) e)
  have hs : spatial x ∈ tsupport (box l r) :=
    tsupport_comp_subset_preimage (cutoff l r)
      (show Continuous spatial by unfold spatial; fun_prop)
      (tsupport_mul_subset_left (f := (cutoff l r) ∘ spatial) (g := (pulse s) ∘ time) e)
  have y := pulse_time s ht
  rw [mem_closedBall,Real.dist_eq] at y
  have j : |x i.castSucc| ≤ d+1 := box_support a b hs i
  linarith only [j,u,y,abs_add_le (time x-s) s,show |time x-s+s| = |time x| by rw [sub_add_cancel]]

theorem profile_compact (s l r : ℝ) : HasCompactSupport (profile s l r) := by
  have h := profile_support (le_max_left |l| |r|) (le_max_right |l| |r|) (le_refl |s|)
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (h.trans (region_ball (by positivity)))

def packet (s l r : ℝ) : YangMills.TestFunction :=
  (profile_compact s l r).toSchwartzMap (profile_smooth s l r)

theorem packet_apply (s l r : ℝ) (x : Spacetime) :
    packet s l r x = cutoff l r (spatial x) * pulse s (time x) := rfl

theorem support (n : ℕ) (u : |s| ≤ R) :
    tsupport (packet s n n) ⊆ region ((n:ℝ)+R+3) :=
  profile_support (abs_of_nonneg (Nat.cast_nonneg _)).le
    (abs_of_nonneg (Nat.cast_nonneg _)).le u

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.pulse
#print axioms WilsonPublicCheck.Charge.pulse_apply
#print axioms WilsonPublicCheck.Charge.pulse_time
#print axioms WilsonPublicCheck.Charge.pulse_integral
#print axioms WilsonPublicCheck.Charge.norm_split
#print axioms WilsonPublicCheck.Charge.coord_bounds
#print axioms WilsonPublicCheck.Charge.region_ball
#print axioms WilsonPublicCheck.Charge.profile
#print axioms WilsonPublicCheck.Charge.profile_smooth
#print axioms WilsonPublicCheck.Charge.profile_support
#print axioms WilsonPublicCheck.Charge.profile_compact
#print axioms WilsonPublicCheck.Charge.packet
#print axioms WilsonPublicCheck.Charge.packet_apply
#print axioms WilsonPublicCheck.Charge.support
