import math.D3Constraint
import math.D3TraceMoves

/-!
# Physical jumps and the trace algebra

The binomial combination preserves the constraint in both directions.
For the lowering rule compare adjoints on the entire alternating
space, including states with a center excitation.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N]

theorem lower_mem (k : ℕ) {p : MatrixOscillator.Poly (Fin N)} (hp : p ∈ relative N) :
    MatrixOscillator.lower id k (particlePower N k) p ∈ relative N := by
  rw [MatrixOscillator.lower,LinearMap.smul_apply,real_power,← restrict_power]
  exact (relative N).smul_mem _ (relative_iter (power_mem _) hp _)

theorem annihilate_formula (k : ℕ) {y : Table N} (hy : y ∈ constrained N) :
    expand N (annihilate N k y) =
      MatrixOscillator.lower id k (particlePower N k) (expand N y) := by
  obtain ⟨z,hz⟩ := (complete _).mpr (lower_mem k ((constraint y).mp hy)).1
  have h (x : Table N) :
      ⟪embed (expand N x),embed (expand N (annihilate N k y))⟫_ℂ =
        ⟪embed (expand N x),embed (expand N z)⟫_ℂ := by
    rw [← reverse_pair,create_formula,hz,lower_adjoint (e := id) (fun _ => rfl)
      (particle_homogeneous N k)]
  rw [← hz]
  apply CompletedFock.injective
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ),inner_sub_right,← map_sub,← map_sub,h,sub_self]

theorem create_preserves (k : ℕ) {x : Table N} (hx : x ∈ constrained N) :
    create N k x ∈ constrained N := by
  rw [constraint,create_formula,← restrict_power]
  exact relative_mul (power_mem _) ((constraint x).mp hx)

theorem annihilate_preserves (k : ℕ) {x : Table N} (hx : x ∈ constrained N) :
    annihilate N k x ∈ constrained N := by
  rw [constraint,annihilate_formula k hx]
  exact lower_mem _ ((constraint x).mp hx)

def step (a : Letter N) := if a.2 then create N (order a) else annihilate N (order a)

theorem preserves (a : Letter N) {x : Table N} (hx : x ∈ constrained N) :
    step a x ∈ constrained N := by
  unfold step
  split
  · exact create_preserves _ hx
  exact annihilate_preserves _ hx

theorem step_formula (a : Letter N) {x : Table N} (hx : x ∈ constrained N) :
    expand N (step a x) = operate id (particlePower N) a (expand N x) := by
  unfold step operate
  split
  · exact create_formula _ _
  exact annihilate_formula _ hx

def word : List (Letter N) → Table N
  | [] => ket (zeroIndex positiveCharge)
  | a :: w => step a (word w)

theorem word_mem (w : List (Letter N)) : word w ∈ constrained N := by
  induction w with
  | nil => exact (ket_constraint _).mpr rfl
  | cons a _ ih => exact preserves a ih

theorem word_formula (w : List (Letter N)) : expand N (word w) = particleWord w := by
  induction w with
  | nil => rw [word,expand_ket,state,rest,Slater.ground_det,particleWord]
  | cons a w ih => rw [word,step_formula a (word_mem w),ih,particleWord]

def response (w : List (Letter N)) := vector N ⟨word w,word_mem w⟩

theorem word_matrix (w : List (Letter N)) :
    identify N ⟨word w,word_mem w⟩ = ⟨matrixWord w,matrixWord_mem w⟩ := by
  apply (correspondence N).injective
  apply Subtype.ext
  rw [correspondence_apply,diagonal,correspondence_apply]
  exact (word_formula w).trans (word_radial w).symm

end
end Theory.Giant.Sea
