import math.WallScale

/-!
# Three distances for testing an integrated gradient

The observation length is one more than the number of spatial
steps covered by the original slab. The two end distances and the
center have exact limits after scaling by the square root of time.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def spanAt (k : ℕ) (t : ℝ) := 2 * WallScale.width k t
def separation (L j : ℕ) := (2*j+1)*(2*L)

def measured (L : ℕ) (v : ℕ → ℝ) (j : ℕ) :=
  v (separation L j - (L+1)) + v (separation L j + (L+1)) - 2 * v (separation L j)

theorem apart {L : ℕ} (p : 0 < L) (j : ℕ) : L+1 ≤ separation L j :=
  le_trans (show L+1 ≤ 2*L by omega) (Nat.le_mul_of_pos_left _ (by omega))

variable {X : Type*} {l : Filter X} {T : X → ℝ} (h : Tendsto T l atTop)
include h

theorem rounding : Tendsto (fun x => (⌈√(T x)⌉₊:ℝ)/√(T x)) l (𝓝 1) := by
  have u := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_sqrt_atTop.comp h)).const_add 1
  rw [add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [h.eventually (eventually_gt_atTop 0)] with x p
    exact (one_le_div (sqrt_pos.mpr p)).mpr (Nat.le_ceil _)
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with x p
  have q := sqrt_pos.mpr p
  simpa only [add_div,div_self q.ne',Function.comp_apply] using
    (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one q.le).le q.le)

theorem scaled (k : ℕ) {S : X → ℕ} {a b : ℝ}
    (e : ∀ᶠ x in l, (S x:ℝ) = a*spanAt k (T x)+b) :
    Tendsto (fun x => (S x:ℝ)^2/T x) l (𝓝 (a^2*(4*(k:ℝ)^2))) := by
  have u := ((rounding h).const_mul (a*2*k)).add
    ((tendsto_const_nhds (x:=b)).div_atTop (tendsto_sqrt_atTop.comp h))
  have v := u.pow 2
  rw [show (a*2*(k:ℝ)*1+0)^2 = a^2*(4*(k:ℝ)^2) by ring] at v
  apply v.congr'
  filter_upwards [e,h.eventually (eventually_gt_atTop 0)] with x q p
  dsimp only [Pi.add_apply,Function.comp_apply]
  rw [q,spanAt,WallScale.width]
  push_cast
  rw [← mul_div_assoc,← add_div,div_pow,sq_sqrt p.le]
  ring

theorem count_limit (k : ℕ) :
    Tendsto (fun x => ((spanAt k (T x)+1:ℕ):ℝ)^2/T x) l (𝓝 (4*(k:ℝ)^2)) := by
  have u := scaled h k (S:=fun x => spanAt k (T x)+1) (a:=1) (b:=1)
    (Eventually.of_forall fun _ => by simp)
  simpa only [one_pow,one_mul] using u

theorem distances (k : ℕ) (p : 0 < k) (j : ℕ) :
    let L := fun x => spanAt k (T x)
    let d := fun x => separation (L x) j
    Tendsto (fun x => ((d x - (L x+1):ℕ):ℝ)^2/T x) l (𝓝 ((4*(j:ℝ)+1)^2*(4*(k:ℝ)^2))) ∧
    Tendsto (fun x => ((d x:ℕ):ℝ)^2/T x) l (𝓝 ((4*(j:ℝ)+2)^2*(4*(k:ℝ)^2))) ∧
    Tendsto (fun x => ((d x + (L x+1):ℕ):ℝ)^2/T x) l (𝓝 ((4*(j:ℝ)+3)^2*(4*(k:ℝ)^2))) := by
  intro L d
  refine ⟨scaled h k (b:= -1) ?_,scaled h k (b:=0) ?_,scaled h k (b:=1) ?_⟩
  · filter_upwards [h.eventually (eventually_gt_atTop 0)] with x q
    have v : 0 < L x := Nat.mul_pos (by decide : 0 < 2) (WallScale.positive p q)
    rw [Nat.cast_sub (apart v j)]
    unfold L separation
    push_cast
    ring
  · filter_upwards with x
    unfold d L separation
    push_cast
    ring
  filter_upwards with x
  unfold d L separation
  push_cast
  ring

end
end Theory.SlabDifference
