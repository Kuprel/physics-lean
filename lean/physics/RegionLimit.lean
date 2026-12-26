import math.RegionLimit
import physics.BulkDistribution
import physics.ShellResponse

namespace Theory.DecaySeries
open Real Filter Topology ShellEstimates PowerClustering
open ShellResponse (loss)
open QuarticPressure (price)
noncomputable section

def envelope (M : ℝ) (p c j : ℕ) :=
  ((area j:ℝ) * amplitude M p (scale c j) +
    (D M p * WickTail.rate (area j) + 1)) * exp (-(j:ℝ)/16)

theorem summable (M : ℝ) (p c : ℕ) : Summable (envelope M p c) := by
  have u : Poly (fun j => WickTail.rate (area j)) :=
    ((Poly.const _).mul growth).mul (.const _)
  exact ((growth.mul (amp M p c)).add (((Poly.const _).mul u).add (.const _))).decay

theorem rate_pos (j : ℕ) : 0 ≤ WickTail.rate (area j) := by
  unfold WickTail.rate GreenScales.errorConstant GreenPowers.level
  positivity

theorem nonneg {M : ℝ} (h : 0 ≤ M) (p c j : ℕ) : 0 ≤ envelope M p c j := by
  have := amp_pos h p (scale c j)
  have := cost_pos M p
  have := rate_pos j
  unfold envelope
  positivity

theorem beats {t : ℝ} {c : ℕ} (b : 2*price*t+1 ≤ c * log 2) (j : ℕ) :
    exp (2*price*t*area j) / 2^scale c j ≤ exp (-(j:ℝ)/16)^2 := by
  have q := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) (area j))
  have e : (2:ℝ)^scale c j = exp ((scale c j:ℝ) * log 2) := by
    rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [e,← exp_sub,sq,← exp_add,exp_le_exp,scale,Nat.cast_mul]
  linarith only [q,big j,Nat.cast_nonneg (α := ℝ) j]

theorem major {t : ℝ} {c : ℕ} (b : 2*price*t+1 ≤ c * log 2) (M : ℝ) (p j : ℕ) :
    loss M t (area j) (area j) j p (scale c j) ≤ envelope M p c j := by
  unfold loss envelope
  rw [add_mul,mul_assoc (area j:ℝ)]
  apply add_le_add le_rfl
  let z := D M p * WickTail.rate (area j)
  have a : 0 ≤ z := mul_nonneg (cost_pos M p) (rate_pos j)
  have d : z ≤ (z+1)^2 := by linarith only [sq_nonneg z,a]
  refine sqrt_le_iff.mpr ⟨mul_nonneg (add_nonneg a zero_le_one) (exp_pos _).le,?_⟩
  rw [mul_pow]
  refine (le_of_eq ?_).trans (mul_le_mul d (beats b j) (by positivity) (sq_nonneg _))
  unfold z
  ring

theorem series (t : ℝ) : ∃ c : ℕ, ∀ (M : ℝ) (p j : ℕ),
    loss M t (area j) (area j) j p (scale c j) ≤ envelope M p c j := by
  obtain ⟨c,h⟩ := exists_nat_ge ((2*price*t+1)/log 2)
  exact ⟨c,major ((div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp h)⟩

end
end Theory.DecaySeries

/-!
# Uniform independence from the interaction outside a large window

For each fixed moment order and bounded family of compactly supported
positive tests, a single finite agreement radius works for every torus,
every mesh, and every pair of admissible exterior interaction profiles.
-/
namespace Theory.RegionLimit
open Real Filter Topology QuarticLattice
open ShellResponse (loss value)
open WindowGeometry DecaySeries
open BulkCorrelations (Sample)
noncomputable section

variable {n : ℕ} {f w v : Site n → ℝ} {t r M : ℝ}

theorem step (ht : 0 ≤ t) (hs : 2*t ≤ UniformClustering.radius)
    (hw : Region w) (h : Sample M f) (b : Supported f r) (p k : ℕ)
    {j : ℕ} (hj : 1 ≤ (j:ℝ)) (hr : r ≤ j) :
    |cut t hw f p (j+1) - cut t hw f p j| ≤
      loss M t (area j) (area j) j p k * t := by
  have a : WickTail.Local (inside w j + band w j) (area j) :=
    (WindowGeometry.split w j).symm ▸ volume hw j
  unfold cut
  rw [equal _ (part hw (j+1)).pos a.nonneg (WindowGeometry.split w j).symm]
  exact ShellResponse.change ht hs (part hw j).pos (localBand hw j) a h p k hj (far w b hr)

theorem common (ht : 0 ≤ t) (hs : 2*t ≤ UniformClustering.radius)
    (M r : ℝ) (p : ℕ) (m : 0 ≤ M) :
    ∃ a : ℕ → ℝ, Summable a ∧ (∀ j, 0 ≤ a j) ∧
      ∀ {n : ℕ} {w f : Site n → ℝ} (hw : Region w), Sample M f → Supported f r →
      ∀ i : ℕ, 1 ≤ (i:ℝ) → r ≤ i →
        |value t hw.pos f p - cut t hw f p i| ≤ ∑' k, a (k+i) := by
  obtain ⟨c,d⟩ := series t
  let a := fun j => envelope M p c j * t
  have y : Summable a := (summable M p c).mul_right t
  have u (j : ℕ) : 0 ≤ a j := mul_nonneg (nonneg m p c j) ht
  refine ⟨a,y,u,?_⟩
  intro n w f hw h b i hi ri
  obtain ⟨j,l,e⟩ := full hw t f p i
  rw [← e]
  refine tail y u l (fun k ik => ?_)
  have z : (i:ℝ) ≤ k := by exact_mod_cast ik
  exact (step ht hs hw h b p (scale c k) (hi.trans z) (ri.trans z)).trans
    (mul_le_mul_of_nonneg_right (d M p k) ht)

/-- The radius can be chosen before the mesh or the exterior profile. -/
theorem uniform (ht : 0 ≤ t) (hs : 2*t ≤ UniformClustering.radius)
    (M r : ℝ) (p : ℕ) (m : 0 ≤ M) {ε : ℝ} (u : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ {n : ℕ} {w v f : Site n → ℝ} (hw : Region w) (hv : Region v),
      Sample M f → Supported f r → (∀ z, radius z ≤ R → w z = v z) →
      |value t hw.pos f p - value t hv.pos f p| < ε := by
  obtain ⟨a,_,_,b⟩ := common ht hs M r p m
  have y : ∀ᶠ i : ℕ in atTop, ∑' k, a (k+i) < ε/2 :=
    (tendsto_sum_nat_add a).eventually (gt_mem_nhds (by linarith))
  obtain ⟨i,e,q,l⟩ := (y.and ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))))).exists
  refine ⟨2*i,by linarith only [l],?_⟩
  intro n w v f hw hv h k g
  have x : inside w i = inside v i := by
    ext z
    unfold inside
    split
    next j => exact g z j
    rfl
  have d := b hw h k i l q
  have j := b hv h k i l q
  have c : cut t hw f p i = cut t hv f p i := equal t _ _ x _ _
  rw [c] at d
  rw [abs_sub_comm] at j
  exact (abs_sub_le _ (cut t hv f p i) _).trans_lt (by linarith only [d,j,e])

end
end Theory.RegionLimit
