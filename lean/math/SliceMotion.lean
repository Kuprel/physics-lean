import math.SliceField
import math.SlabSpace

/-!
# Reflection and translation of time slices

Reflection fixes the field at time zero before any quotient. Clock
shifts and reflection at nonzero times agree in all state pairings.
-/
namespace Theory.SliceMotion
open QuarticLattice Finset SliceMoments SliceField
open BulkDistribution (coord)

open BulkSymmetry (Motion mirror)
open ForwardShift (Clock Size tick)
open BulkPackets (clock)

open Filter Topology
open scoped Fin.CommRing
noncomputable section
variable {t s : ℝ}

theorem zero : BulkTransport.round 0 = (0 : Times) := by
  funext n
  simp [BulkTransport.round]

def steps (s : ℝ) : Clock := fun n => ⌊s*((n:ℝ)+1)⌋₊

theorem steps_size (_hs : 0 ≤ s) : Size 0 (steps s) := by
  obtain ⟨C,h⟩ := ForwardShift.represents s
  refine ⟨C,?_⟩
  filter_upwards [h] with n a
  exact ⟨(Nat.floor_le_ceil _).trans a.1,
    mul_nonneg (Nat.cast_nonneg _) (MassiveGreen.spacing_pos n).le⟩

theorem interior {x : ℕ → ℝ} {s : ℝ} (h : Tendsto x limit (𝓝 s)) :
    ∀ᶠ n in limit, 2 * |x n| < (n:ℝ)+1 := by
  filter_upwards [h.abs.eventually (gt_mem_nhds (lt_add_one |s|)),
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(|s|+1)))).filter_mono
      ((SchwingerLimit.refines _).trans QuarticTori.large)] with n hn a
  linarith only [hn,a]

theorem sum_limit {i j : Times} {r : ℝ} (hi : Tendsto (fun n => coord (i n)) limit (𝓝 s))
    (hj : Tendsto (fun n => coord (j n)) limit (𝓝 r)) :
    Tendsto (fun n => coord ((i+j) n)) limit (𝓝 (s+r)) := by
  apply (hi.add hj).congr'
  filter_upwards [interior (hi.add hj)] with n hn
  exact (BulkTransport.add_axis (i n) (j n) hn).symm

theorem reverse_limit {i : Times} (hi : Tendsto (fun n => coord (i n)) limit (𝓝 s)) :
    Tendsto (fun n => coord ((-i) n)) limit (𝓝 (-s)) := by
  apply hi.neg.congr'
  filter_upwards [interior hi.neg] with n hn
  have a : coord (0:Axis n) = 0 := by simp [coord]
  have e := BulkTransport.sub_axis (0:Axis n) (i n) (by rw [a, zero_sub]; exact hn)
  rw [a,zero_sub,zero_sub] at e
  exact e.symm

theorem clock_limit (hs : 0 ≤ s) :
    Tendsto (fun n => coord (clock s n : Axis n)) limit (𝓝 s) := by
  rcases hs.eq_or_lt with e|p
  · rw [← e]
    simp [clock, ForwardShift.rounded, coord]
  exact ((continuous_fst.tendsto (s,(0:ℝ))).comp (BulkPackets.accurate p)).mono_left (SchwingerLimit.refines _)

end
end Theory.SliceMotion
