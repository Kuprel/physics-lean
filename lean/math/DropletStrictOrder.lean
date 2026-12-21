import math.DropletInteger

/-!
# Strict increase of all admissible equal-order ratios below rank 26

The earlier non-strict check is enough for a pair. Interpolation at
three distinct starting exponents uses strict increase. This is the
entire finite interval required by the lower bound.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {N k l q : ℕ}

def strictTest (N : ℕ) : Bool :=
  (List.range (N+1)).all fun k => (List.range (k+1)).all fun q =>
    decide (2 ≤ q ∧ q+2 ≤ k →
      scaled N (k-q) * scaled N (prev k q) < scaled N (prev k q-q) * scaled N k)

set_option maxHeartbeats 6000000 in
theorem strict_below : (List.range 26).all strictTest = true := by decide +kernel

theorem target_lt (hn : N < 26) (hk : k ≤ N) (hq : 2 ≤ q) (hl : q ≤ l)
    (hlk : l < k) (el : l-q ≠ 1) (ek : k-q ≠ 1) : target N k q < target N l q := by
  have ok := List.all_eq_true.mp strict_below N (List.mem_range.mpr hn)
  have a := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
  have b := of_decide_eq_true (List.all_eq_true.mp a q (List.mem_range.mpr (by omega)))
  have hp : l ≤ prev k q ∧ prev k q < k ∧ prev k q-q ≠ 1 := by
    unfold prev
    split <;> omega
  refine lt_of_lt_of_le ?_ (order_le (k:=prev k q) (q:=q) (by omega)
    (List.all_eq_true.mp below26 N (List.mem_range.mpr hn)) (by omega) hq hl hp.1 el hp.2.2)
  exact lt_of_not_ge fun v => (b ⟨hq,by omega⟩).not_ge ((scaled_le (by omega)
    (by omega) hk (by omega) (by omega)).mpr v)

end
end Theory.Droplet.MomentFit
