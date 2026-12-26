import math.EventInnerCubic

/-!
# Matching the cubic to the original exterior

The join preserves the value and both derivatives. This proof also
handles the derivative at the join itself. The interior need not
belong to the domain where the original lapse had physical meaning.
-/
namespace Theory.EventGeometry.Spherical.Cubic
noncomputable section
open Real Set Filter Topology

def glue (s : ℝ) (l r : ℝ → ℝ) (x : ℝ) := if x < s then l x else r x

theorem glue_left {s x : ℝ} {l r : ℝ → ℝ} (v : l s = r s) (z : x ≤ s) :
    glue s l r x = l x := by
  rcases z.eq_or_lt with rfl|w
  · simp [glue,v]
  · simp [glue,w]

theorem glue_right {s x : ℝ} {l r : ℝ → ℝ} (z : s ≤ x) : glue s l r x = r x :=
  ite_eq_right (not_lt.mpr z)

theorem glue_deriv {s x : ℝ} {l r p q : ℝ → ℝ} (v : l s = r s) (w : p s = q s)
    (a : HasDerivAt l (p x) x) (b : s ≤ x → HasDerivAt r (q x) x) :
    HasDerivAt (glue s l r) (glue s p q x) x := by
  rcases lt_trichotomy x s with h|rfl|h
  · rw [glue_left w h.le]
    exact a.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun y hy => glue_left v (le_of_lt hy))
  · rw [glue_right le_rfl]
    rw [w] at a
    have m : HasDerivWithinAt (glue x l r) (q x) (Iic x) x :=
      a.hasDerivWithinAt.congr_of_mem (fun _ e => glue_left v e) (by simp)
    have n : HasDerivWithinAt (glue x l r) (q x) (Ici x) x :=
      (b le_rfl).hasDerivWithinAt.congr_of_mem (fun _ e => glue_right e) (by simp)
    apply hasDerivWithinAt_univ.mp
    simpa only [Iic_union_Ici] using m.union n
  · rw [glue_right h.le]
    exact (b h.le).congr_of_eventuallyEq ((lt_mem_nhds h).mono fun _ hy => glue_right (le_of_lt hy))

variable (G : Exterior) (s c : ℝ)

def leftF (x : ℝ) := value (G.F s) (G.A s) (G.J s) c (s-x)
def leftA (x : ℝ) := first (G.A s) (G.J s) c (s-x)
def leftJ (x : ℝ) := second (G.J s) c (s-x)

theorem matchF : leftF G s c s = G.F s := by simp [leftF,value]
theorem matchA : leftA G s c s = G.A s := by simp [leftA,first]
theorem matchJ : leftJ G s c s = G.J s := by simp [leftJ,second]

theorem differentiableF (x : ℝ) : HasDerivAt (leftF G s c) (leftA G s c x) x := by
  have d := (hasDerivAt_id' x).const_sub s
  apply ((((d.const_mul (G.A s)).const_sub (G.F s)).add
    (((d.pow 2).const_mul (G.J s)).div_const 2)).add ((d.pow 3).const_mul c)).congr_deriv
  norm_num [leftA,first]
  ring

theorem differentiableA (x : ℝ) : HasDerivAt (leftA G s c) (leftJ G s c x) x := by
  have d := (hasDerivAt_id' x).const_sub s
  apply (((d.const_mul (G.J s)).const_sub (G.A s)).sub
    ((d.pow 2).const_mul (3*c))).congr_deriv
  norm_num [leftJ,second]
  ring

theorem joinedF (h : G.h ≤ s) (x : ℝ) :
    HasDerivAt (glue s (leftF G s c) G.F) (glue s (leftA G s c) G.A x) x :=
  glue_deriv (matchF G s c) (matchA G s c) (differentiableF G s c x)
    (fun b => G.first x (h.trans b))

theorem joinedA (h : G.h ≤ s) (x : ℝ) :
    HasDerivAt (glue s (leftA G s c) G.A) (glue s (leftJ G s c) G.J x) x :=
  glue_deriv (matchA G s c) (matchJ G s c) (differentiableA G s c x)
    (fun b => G.second x (h.trans b))

end
end Theory.EventGeometry.Spherical.Cubic
