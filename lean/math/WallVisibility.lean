import math.DetectorPacking
import math.UnsolvedTargets

/-!
# A variable-width test for long-range energy correlations

At time t a detector of width W only needs a fraction W/(C√t) of
the unrestricted score. The number of copies can depend on the box.
The packing estimate must hold simultaneously for every choice
that fits within the stated spatial span.
-/
namespace Theory.WallVisibility
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter

def time (x : Box) : ℝ := 2+2*(x.1:ℝ)

theorem positive (x : Box) : 0 < time x := by unfold time; positivity

def visible (p : Wall) (C : ℝ) (x : Box) : Prop :=
  0 < p.total x ∧ ∃ w : ℕ, 0 < w ∧ 2*(w:ℝ) ≤ C*Real.sqrt (time x) ∧
    ∃ q ∈ p.scores x w, 2*(w:ℝ)*p.total x ≤ C*Real.sqrt (time x)*q

/-- B is the squared norm of the single-step difference of the target. -/
def packing (p : Wall) (B : Box → ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ x in late, 0 ≤ B x ∧
    ∀ N w : ℕ, 0 < N → 0 < w → ((N:ℝ)*(2*w))^2 ≤ D*time x →
      ∀ q ∈ p.scores x w, 4*p.total x ≤ N*q → p.total x ≤ ((N:ℝ)*(2*w))^2*B x

variable {p : Wall} {B : Box → ℝ} {D ε C : ℝ} {x : Box}

def constant (D ε : ℝ) := max (Real.sqrt D) (Real.sqrt D / ε)

theorem constant_pos (d : 0 < D) (ε : ℝ) : 0 < constant D ε :=
  (Real.sqrt_pos_of_pos d).trans_le (le_max_left _ _)

theorem fixed (d : 0 < D) (e : 0 < ε) (h : p.captures D ε x) :
    visible p (constant D ε) x := by
  obtain ⟨a,w,b,u,q,k,v⟩ := h
  have z := Real.sqrt_le_sqrt (show (2*(w:ℝ))^2 ≤ D*time x from u)
  rw [Real.sqrt_sq (by positivity),Real.sqrt_mul d.le] at z
  have t : 0 ≤ Real.sqrt (time x) := Real.sqrt_nonneg _
  refine ⟨a,w,b,z.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t),q,k,?_⟩
  have f : Real.sqrt D ≤ constant D ε * ε := (div_le_iff₀ e).mp (le_max_right _ _)
  calc
    _ ≤ (Real.sqrt D*Real.sqrt (time x))*p.total x :=
        mul_le_mul_of_nonneg_right z a.le
    _ ≤ (constant D ε*ε*Real.sqrt (time x))*p.total x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f t) a.le
    _ = constant D ε*Real.sqrt (time x)*(ε*p.total x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v (mul_nonneg (constant_pos d ε).le t)

theorem allocate (c : 0 < C) (h : visible p C x) :
    ∃ N w : ℕ, 0 < N ∧ 0 < w ∧ ((N:ℝ)*(2*w))^2 ≤ 25*C^2*time x ∧
      ∃ q ∈ p.scores x w, 4*p.total x ≤ N*q := by
  obtain ⟨v,w,hw,wide,q,hq,gain⟩ := h
  obtain ⟨N,n,a,b⟩ := DetectorPacking.choose_copies c (positive x) (by positivity) wide v gain
  exact ⟨N,w,n,hw,b,q,hq,a⟩

theorem quantitative (c : 0 < C) (h : packing p B) :
    ∀ᶠ x in late, visible p C x → 1/(25*C^2)*p.total x ≤ time x*B x := by
  filter_upwards [h (25*C^2) (by positivity)] with x b v
  obtain ⟨N,w,n,u,d,q,hq,g⟩ := allocate c v
  have l := (b.2 N w n u d q hq g).trans (mul_le_mul_of_nonneg_right d b.1)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [l]

theorem forces (c : 0 < C) (h : packing p B) (v : ∃ᶠ x in late, visible p C x) :
    ∃ᶠ x in late, 1/(25*C^2)*p.total x ≤ time x*B x :=
  (v.and_eventually (quantitative c h)).mono fun _ a => a.2 a.1

end
end Theory.WallVisibility
