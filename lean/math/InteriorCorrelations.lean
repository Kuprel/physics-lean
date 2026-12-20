import math.TraceFromInterior
import math.TraceMoments

/-!
# A nonzero connected signal from the interior

Insert a vacuum reading at a time and take the height limit at
each insertion. No exchange of the limits of unbounded products
is needed. The resulting fourth cumulant distinguishes all ranks.
-/
namespace Theory.FiniteHolography
noncomputable section
set_option autoImplicit false
open MatrixOscillator Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

def prepared (D : Data n) : List (Letter n) → ParticleSpace n
  | [] => filled n
  | a::w => limUnder atTop (fun y => channel D a y (prepared D w))

def moment (D : Data n) (w : List (Letter n)) := ⟪filled n,prepared D w⟫_ℂ

def signal (d : 2 ≤ n) (D : Data n) := connected d (moment D)

variable [NeZero n] {D : Data n}

theorem Reads.prepared_eq (h : Reads D) (w : List (Letter n)) :
    prepared D w = particleState w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [prepared,ih]
    exact (h.on_word a w).limUnder_eq

theorem Reads.insertion (h : Reads D) (a : Letter n) (w : List (Letter n)) :
    Tendsto (fun y => channel D a y (prepared D w)) atTop (𝓝 (prepared D (a::w))) := by
  simp only [h.prepared_eq]
  exact h.on_word a w

theorem Reads.moment_eq (h : Reads D) (w : List (Letter n)) :
    moment D w = FieldGraph.value matrixState w := by
  rw [moment,h.prepared_eq,correlations]
  rfl

theorem Reads.fourth (h : Reads D) (d : 2 ≤ n) :
    signal d D = 16 * ((n:ℂ)^2-1) := by
  rw [signal,show moment D = FieldGraph.value matrixState from funext h.moment_eq,
    matrix_connected,dim_cast]

theorem Reads.nonzero (h : Reads D) (d : 2 ≤ n) : signal d D ≠ 0 := by
  rw [h.fourth d,← dim_cast]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by have := dim_min d; omega))

theorem distinguish {m : ℕ} [NeZero m] {E : Data m} (h : Reads D) (g : Reads E)
    (d : 2 ≤ n) (e : 2 ≤ m) : signal d D = signal e E ↔ n = m := by
  rw [h.fourth d,g.fourth e,mul_right_inj' (by norm_num : (16:ℂ) ≠ 0),sub_left_inj]
  exact_mod_cast (show n^2 = m^2 ↔ n = m by exact pow_left_inj₀ (by omega) (by omega) (by decide))

end
end Theory.FiniteHolography
