import FromAxioms.SliceField
import FromAxioms.SlabSpace

/-!
# Reflection and translation of time slices

Reflection fixes the field at time zero before any quotient. Clock
shifts and reflection at nonzero times agree in all state pairings.
-/
namespace FromAxioms.SliceMotion
open QuarticLattice Finset SliceMoments SliceField
open BulkDistribution (coord)
open BulkState (algebra state)
open BulkTransport (Agree)
open BulkSymmetry (Motion mirror)
open ForwardShift (T Clock Size tick)
open BulkPackets (clock)
open SlabContraction (Local)
open SmearFourth (Weak)
open Filter Topology
open scoped Fin.CommRing
noncomputable section
variable {t s : ℝ} (ht : Weak t)

theorem zero : BulkTransport.round 0 = (0 : Times) := by
  funext n
  simp [BulkTransport.round]

theorem reflected (i : Times) (g : Profile) :
    Motion.act ht mirror (wall ht i g) = wall ht (-i) g := by
  apply Subtype.ext
  funext n x
  change (wall ht i g).val n (mirror.turn x) = _
  rw [wall_read,wall_read]
  rfl

theorem fixed (g : Profile) : Motion.act ht mirror (field ht 0 g) = field ht 0 g := by
  rw [field, zero, reflected, neg_zero]

theorem translate (v i : Times) (g : Profile) :
    Motion.act ht (BulkSymmetry.move fun n => (v n,0)) (wall ht i g) = wall ht (i+v) g := by
  apply Subtype.ext
  funext n x
  change (wall ht i g).val n ((BulkSymmetry.move fun n => (v n,0)).turn x) = _
  rw [wall_read,wall_read]
  apply congrArg (spacing n * ·)
  apply sum_congr rfl
  intro j _
  change sample g n j * x (i n+v n,j+0) = _
  rw [add_zero]
  rfl

theorem shifted (v : Clock) (i : Times) (g : Profile) :
    T ht v (wall ht i g) = wall ht (i + fun n => (v n : Axis n)) g :=
  translate ht _ i g

theorem local_zero (g : Profile) : Local ht (field ht 0 g) := by
  rintro v ⟨C,h⟩
  rw [field, zero, shifted, zero_add]
  filter_upwards [h, (eventually_ge_atTop (2*C)).filter_mono QuarticTori.large] with n hn b
  let f := SliceEnergy.coeff (v n : Axis n) (sample g n)
  have a : 2*v n < (n+1)*(n+1) := (Nat.mul_le_mul_left 2 hn.1).trans_lt (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le b) (Nat.succ_pos n))
  have e (p : Site n) (hp : f p ≠ 0) : 2*p.1.val < (n+1)*(n+1) := by
    have i : p.1 = (v n : Axis n) := by
      by_contra q
      exact hp (if_neg q)
    rw [i, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact a
  refine ⟨PositiveTime.read f, by unfold PositiveTime.read; fun_prop, fun x => ?_⟩
  rw [← PositiveTime.eval_read e]
  exact SliceMoments.read ht _ (bounded g) n x

def steps (s : ℝ) : Clock := fun n => ⌊s*((n:ℝ)+1)⌋₊

theorem steps_size (_hs : 0 ≤ s) : Size 0 (steps s) := by
  obtain ⟨C,h⟩ := ForwardShift.represents s
  refine ⟨C,?_⟩
  filter_upwards [h] with n a
  exact ⟨(Nat.floor_le_ceil _).trans a.1,
    mul_nonneg (Nat.cast_nonneg _) (MassiveGreen.spacing_pos n).le⟩

theorem local_field (hs : 0 ≤ s) (g : Profile) : Local ht (field ht s g) := by
  have h := SlabContraction.later ht (local_zero ht g) (steps_size hs)
  have e : (fun n => (steps s n : Axis n)) = BulkTransport.round s := by
    funext n
    rw [steps, BulkTransport.round, ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ s*((n:ℝ)+1)),
      Int.cast_natCast]
  rwa [field, zero, shifted, zero_add, e] at h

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

theorem reflection (s : ℝ) (g : Profile) :
    Agree ht (Motion.act ht mirror (field ht s g)) (field ht (-s) g) := by
  rw [field, reflected]
  exact agree ht (reverse_limit (approx s)) g

theorem shifted_agree (v : Times) (hv : Tendsto (fun n => coord (v n)) limit (𝓝 s))
    (r : ℝ) (g : Profile) :
    Agree ht (Motion.act ht (BulkSymmetry.move fun n => (v n,0)) (field ht r g))
      (field ht (r+s) g) := by
  rw [field, translate]
  exact agree ht (sum_limit (approx r) hv) g

theorem clock_limit (hs : 0 ≤ s) :
    Tendsto (fun n => coord (clock s n : Axis n)) limit (𝓝 s) := by
  rcases hs.eq_or_lt with e|p
  · rw [← e]
    simp [clock, ForwardShift.rounded, coord]
  exact ((continuous_fst.tendsto (s,(0:ℝ))).comp (BulkPackets.accurate p)).mono_left (SchwingerLimit.refines _)

theorem advance (hs : 0 ≤ s) (r : ℝ) (g : Profile) :
    Agree ht (T ht (clock s) (field ht r g)) (field ht (r+s) g) :=
  shifted_agree ht _ (clock_limit hs) r g

variable {I : Type}

theorem transport (p : Motion) (S : Finset I) (x y : I → algebra ht)
    (h : ∀ i, Agree ht (Motion.act ht p (x i)) (y i)) :
    Agree ht (Motion.act ht p (∏ i ∈ S, x i)) (∏ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact fun _ => rfl
  | @insert i S hi ih =>
    intro G
    rw [prod_insert hi,prod_insert hi,Motion.mul,mul_assoc,h i,mul_left_comm,
      ih,mul_left_comm,mul_assoc]

theorem invariant (S : Finset I) (x : I → ℝ) (g : I → Profile) (s : ℝ) :
    state ht (∏ i ∈ S, field ht (x i+s) (g i)) = state ht (∏ i ∈ S, field ht (x i) (g i)) := by
  let p := BulkSymmetry.move fun n => (BulkTransport.round s n,0)
  have e := transport ht p S (fun i => field ht (x i) (g i)) _
    (fun i => shifted_agree ht _ (approx s) (x i) (g i)) 1
  rw [mul_one,mul_one,Motion.state_eq] at e
  exact e.symm

end
end FromAxioms.SliceMotion
