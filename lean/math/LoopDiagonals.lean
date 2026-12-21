import math.LoopCorners

/-!
# Uniform comparison from opposite physical corners

At fixed physical time finite normalized values bound all the
windows needed for the microscopic force.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

variable {X : Type*} {l : Filter X} {u : X → Frame} {c : X → Counter}
  {G : ℝ → ℝ → ℝ} {R T q : ℕ}

theorem Grid.fits (g : Grid l u c G R T) (h : Large R T q) :
    ∀ᶠ x in l, Fits (u x).L (u x).x (6*((u x).d/q)) ∧
      Fits (u x).L (u x).y (6*(q^2*((u x).d/q))) := by
  filter_upwards [g.room] with x w
  let d := (u x).d
  have v : 6*(d/q) ≤ d :=
    (Nat.mul_le_mul_right _ (by have := h.scale; omega : 6 ≤ q)).trans (Nat.mul_div_le d q)
  have a : 6*(q^2*(d/q)) ≤ T*d := by
    rw [sq,Nat.mul_assoc q,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by have := h.height; omega) (Nat.mul_div_le _ _)
  have e : R*d + d ≤ reachSize R T*d := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by unfold reachSize; omega)
  have b : T*d + T*d ≤ reachSize R T*d := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold reachSize; omega)
  rw [g.left,g.down]
  exact ⟨⟨v.trans (Nat.le_mul_of_pos_left _ h.width),(Nat.add_le_add_left v _).trans
    (e.trans w)⟩,⟨a,(Nat.add_le_add_left a _).trans (b.trans w)⟩⟩

def Frame.dMain (u : Frame) (q : ℕ) :=
  opposite u.f u.x u.y (6*(u.d/q)) (6*(q^2*(u.d/q)))
def Frame.dSide (u : Frame) (q : ℕ) :=
  otherPair u.f u.x u.y (6*(u.d/q)) (6*(q^2*(u.d/q)))

def wideMain (H : ℝ → ℝ → ℝ) := H (-6) (-6)+H 6 6-2*H 0 0
def wideSide (H : ℝ → ℝ → ℝ) := H (-6) 6+H 6 (-6)-2*H 0 0

theorem Grid.diagonal_limits (g : Grid l u c G R T) (h : Large R T q) :
    Tendsto (fun x => (u x).dMain q) l (𝓝 (wideMain (offset G R T q))) ∧
    Tendsto (fun x => (u x).dSide q) l (𝓝 (wideSide (offset G R T q))) := by
  have w := (unit_scale g.mesh h.positive).scale 6
  rw [Nat.cast_ofNat,← mul_div_assoc,mul_one] at w
  have a := g.corners h 0 (by norm_num) le_rfl w
  have v : Tendsto (fun x => (c x).apply (u x).f (u x).x (u x).y) l
      (𝓝 (offset G R T q 0 0)) := by
    simp only [offset,zero_div,zero_mul,add_zero,g.left,g.down]
    exact g.read h.center.1 h.center.2 (whole g.mesh _) (whole g.mesh _)
  constructor
  · apply ((a.ll.add a.rr).sub (v.const_mul 2)).congr'
    filter_upwards [g.fits h] with x f
    simp only [view,west,east,south,north,Nat.add_zero,Nat.mul_left_comm (q^2) 6]
    exact ((c x).diagonals _ f.1.left f.2.left).1
  apply ((a.lr.add a.rl).sub (v.const_mul 2)).congr'
  filter_upwards [g.fits h] with x f
  simp only [view,west,east,south,north,Nat.add_zero,Nat.mul_left_comm (q^2) 6]
  exact ((c x).diagonals _ f.1.left f.2.left).2

theorem Grid.permits (g : Grid l u c G R T) (h : Large R T q)
    {B : ℝ} (m : wideMain (offset G R T q) < 2*B)
    (b : wideSide (offset G R T q) < 2*B) :
    ∀ᶠ x in l, Allows (u x) (ruler q (u x).d) B := by
  obtain ⟨a,r⟩ := g.diagonal_limits h
  filter_upwards [(fine_div g.mesh h.positive).eventually (eventually_gt_atTop 0),g.fits h,
    a.eventually (gt_mem_nhds m),r.eventually (gt_mem_nhds b)] with x w v y z
  exact ⟨w,pow_pos h.positive _,v.1,v.2,y.le,z.le⟩

theorem Grid.probes (g : Grid l u c G R T) (h : Large R T q) :
    ∃ m, Probes l u m := by
  let H := offset G R T q
  let B := |wideMain H|+|wideSide H|+1
  have a : wideMain H < 2*B := by
    unfold B
    linarith only [abs_nonneg (wideMain H),abs_nonneg (wideSide H),le_abs_self (wideMain H)]
  have b : wideSide H < 2*B := by
    unfold B
    linarith only [abs_nonneg (wideMain H),abs_nonneg (wideSide H),le_abs_self (wideSide H)]
  refine ⟨_,probes_of_cross (s:=fun x => ruler q (u x).d) (c:=fun j => signedCross H (1/j))
    (by unfold B; positivity : 0 ≤ B) (fine_div g.mesh h.positive) (g.permits h a b)
    (factor_one g.mesh h.positive) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with j p
  exact g.cross h p

end
end Theory.LoopBounds
