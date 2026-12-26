import math.PlaneReflection
import math.HeatBoundary
import math.PhysicalTime
import math.ThinBand
import math.HeatGenerator
import math.StoneConverse
import math.ComplexOrbit

/-!
# From signed continuum tests to the scalar Hamiltonian

For a Schwartz source in a finite forward time slab the reflected vector
itself is regular. Its positive-time matrix elements are the continuum
Schwinger correlations. No time offset is needed for the boundary value.
-/
namespace Theory.BulkPackets
open QuarticLattice MassiveGreen Finset Filter Topology BulkState
open BulkDistribution BulkTransport BulkSymmetry ForwardShift PositiveTime
open ScalarTransfer PlaneReflection

open scoped Fin.CommRing InnerProductSpace
noncomputable section
variable {t : ℝ} {s : ℝ}

def Slab (f : Test) : Prop :=
  ∃ C : ℕ, ∀ z : Plane, f z ≠ 0 → 0 ≤ z.1 ∧ z.1 ≤ C

theorem short {f : Test} (h : Slab f) : Short (fun n => (part f : Site n → ℝ)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C,Eventually.of_forall fun n i p => ?_⟩
  have k : f (point i) ≠ 0 := by
    intro e
    exact p (by simp [part,coeff,e])
  obtain ⟨a,b⟩ := hc _ k
  change 0 ≤ coord i.1 at a
  change coord i.1 ≤ _ at b
  unfold coord at a b
  split at a
  next q =>
    rw [ite_eq_left q,spacing,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
    exact_mod_cast b
  next q =>
    have d := Nat.sub_pos_of_lt i.1.isLt
    exact False.elim (a.not_gt (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (spacing_pos n)))

def clock (s : ℝ) := rounded (s/2)+rounded (s/2)
def displace (s : ℝ) (n : ℕ) : Site n := ((clock s n : Axis n),0)

theorem accurate (hs : 0 < s) :
    Tendsto (fun n => point (displace s n)) QuarticTori.sizes (𝓝 (s,0)) := by
  have q : Tendsto (PhysicalTime.delay (clock s)) QuarticTori.sizes (𝓝 s) := by
    have a := (PhysicalTime.accurate hs).add (PhysicalTime.accurate hs)
    rw [add_halves] at a
    exact a
  apply (q.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))).congr'
  filter_upwards [q.abs.eventually (gt_mem_nhds (lt_add_one |s|)),
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(|s|+1)))).filter_mono
      QuarticTori.large] with n hn a
  have b : 2*|PhysicalTime.delay (clock s) n| < (n:ℝ)+1 := by linarith only [hn,a]
  have e := BulkTransport.interior (n := n) (clock s n:ℤ) (by rw [Int.cast_natCast]; exact b)
  rw [Int.cast_natCast] at e
  change (_,_) = (coord (clock s n:Axis n),coord (0:Axis n))
  rw [location,e,Int.cast_natCast]
  simp only [coord,Fin.val_zero,zero_le,ite_true,Nat.cast_zero,zero_mul]
  rfl

end
end Theory.BulkPackets
