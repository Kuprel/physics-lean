import math.SourceDictionary
import math.DropletContinuation

/-!
# Local cyclicity for upper half-space extensions

Start with a continuous field of positive contractions on the plane.
Vacuum cyclicity for its smoothed operators and time translations on
the whole upper half-space implies the same property on every patch.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open CyclicIsometry CyclicDictionary SpatialSource HamiltonianDictionary Set Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : ℂ → H →L[ℂ] H} {F : Stone.Flow H} {v : H} {D : Set Place}

/-- Conditions on just one model. -/
structure KernelSector (F : Stone.Flow H) (A : ℂ → H →L[ℂ] H) (v : H) : Prop where
  cont : Continuous A
  norm : ∀ z, ‖A z‖ ≤ 1
  positive : ∀ z, (A z).IsPositive
  spectral : TimeEdge.Admissible F
  fixed : ∀ t, F.U t v = v
  total : Total (word (alphabet F (upper A) id) v)

namespace KernelSector
variable (h : KernelSector F A v)
include h

theorem paired {I : Type*} (d : I → Place) : Paired (observe (upper A) d) id :=
  fun i => (extend_positive h.cont h.norm h.positive (d i).1
    (Real.exp_pos (d i).2)).inner_left_eq_inner_right

theorem detect (x y : H) {p : Place}
    (e : ∀ᶠ q in 𝓝 p, ⟪upper A q x,y⟫_ℂ = 0) (r : Place) : ⟪upper A r x,y⟫_ℂ = 0 := by
  let f (z : ℂ) := ⟪x,A z y⟫_ℂ
  have c : Continuous f := continuous_const.inner (h.cont.clm_apply continuous_const)
  have a (z : ℂ) : ‖f z‖ ≤ ‖x‖ * ‖y‖ := by
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left (((A z).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h.norm z))) (norm_nonneg _)
  have eq (q : Place) : ⟪upper A q x,y⟫_ℂ = upper f q :=
    (h.paired id q x y).trans (extend_pair h.cont h.norm q.1 (Real.exp_pos _) x y)
  have b (z : ℂ) : ‖(0:ℂ)‖ ≤ 0 := norm_zero.le
  have k : upper f =ᶠ[𝓝 p] upper (fun _ => (0:ℂ)) := by
    filter_upwards [e] with q hq
    rw [← eq,hq]
    simp [upper, extend]
  rw [eq,continue_upper c continuous_const a b k]
  simp [upper,extend]

theorem patch {p : Place} (hp : D ∈ 𝓝 p) :
    Sector F (upper A) v ((↑) : D → Place) id := by
  let d := ((↑) : D → Place)
  have pair : Paired (alphabet F (upper A) d) (Sum.map Neg.neg id) := by
    rintro (t|i)
    · exact HamiltonianDictionary.paired F t
    · exact h.paired d i
  refine ⟨upper_cont h.cont h.norm,h.spectral,h.fixed,h.paired d,?_⟩
  intro y hy
  apply h.total
  intro l
  induction l generalizing y with
  | nil => exact hy []
  | cons i l ih =>
    have k (j : ℝ ⊕ D) :
        ⟪alphabet F (upper A) d j (word (alphabet F (upper A) id) v l),y⟫_ℂ = 0 := by
      rw [pair j]
      apply ih
      intro r
      rw [← pair j]
      exact hy (j::r)
    cases i with
    | inl t => exact k (.inl t)
    | inr q => exact h.detect _ y (p := p) (eventually_of_mem hp fun r hr => k (.inr ⟨r,hr⟩)) q

end KernelSector
end
end Theory.Droplet
