import math.LoopGeometry

/-!
# Limits at moving integer corners

The one-link offset on the upper sides disappears at fixed physical
resolution. Both unshifted and shifted corner tests therefore have
limits given by the same four physical coordinates.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

variable {X : Type*} {l : Filter X} {u : X → Frame} {c : X → Counter}
  {G : ℝ → ℝ → ℝ} {R T q : ℕ}

def view (u : X → Frame) (c : X → Counter) (i j : X → ℕ) (p : X) :=
  (c p).apply (u p).f (i p) (j p)

def west (u : X → Frame) (a : X → ℕ) (p : X) := (u p).x-a p
def east (u : X → Frame) (a : X → ℕ) (e : ℕ) (p : X) := (u p).x+a p+e
def south (u : X → Frame) (b : X → ℕ) (p : X) := (u p).y-b p
def north (u : X → Frame) (b : X → ℕ) (e : ℕ) (p : X) := (u p).y+b p+e

def offset (G : ℝ → ℝ → ℝ) (R T q : ℕ) (a b : ℝ) := G (R+a/q) (T+b*q)

structure Four (l : Filter X) (u : X → Frame) (c : X → Counter)
    (a b : X → ℕ) (e : ℕ) (H : ℝ → ℝ → ℝ) (v : ℝ) : Prop where
  ll : Tendsto (view u c (west u a) (south u b)) l (𝓝 (H (-v) (-v)))
  lr : Tendsto (view u c (west u a) (north u b e)) l (𝓝 (H (-v) v))
  rl : Tendsto (view u c (east u a e) (south u b)) l (𝓝 (H v (-v)))
  rr : Tendsto (view u c (east u a e) (north u b e)) l (𝓝 (H v v))

theorem Grid.corners (g : Grid l u c G R T) (h : Large R T q) (e : ℕ)
    {v : ℝ} (z : 0 ≤ v) (t : v ≤ 6) {a : X → ℕ}
    (s : approaches l (fun p => (u p).d) a (v/q)) :
    Four l u c a (fun p => q^2*a p) e (offset G R T q) v := by
  obtain ⟨r,w,m,n,j,k⟩ := h.around z t
  have x : approaches l (fun p => (u p).d) (west u a) (R-v/q) := by
    simp only [approaches,west, g.left]
    exact s.lower g.mesh _ r
  have y : approaches l (fun p => (u p).d) (east u a e) (R+v/q) := by
    simp only [approaches,east, g.left]
    exact s.upper g.mesh _ _
  have b := scaled_time h.positive s
  have i : approaches l (fun p => (u p).d) (south u (fun p => q^2*a p)) (T-v*q) := by
    simp only [approaches,south, g.down]
    exact b.lower g.mesh _ w
  have o : approaches l (fun p => (u p).d) (north u (fun p => q^2*a p) e) (T+v*q) := by
    simp only [approaches,north, g.down]
    exact b.upper g.mesh _ _
  constructor <;> simp only [offset,neg_div,neg_mul,← sub_eq_add_neg]
  · exact g.read m j x i
  · exact g.read m k x o
  · exact g.read n j y i
  exact g.read n k y o

def signedCross (H : ℝ → ℝ → ℝ) (v : ℝ) :=
  H v (-v) + H (-v) v - H (-v) (-v) - H v v

theorem Grid.cross (g : Grid l u c G R T) (h : Large R T q) {j : ℕ} (p : 0 < j) :
    Tendsto (fun x => (u x).cross (ruler q (u x).d) j) l
      (𝓝 (signedCross (offset G R T q) (1/(j:ℝ)))) := by
  have a : 1/(j:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast p)
  have b := g.corners h 1 (by positivity) (a.trans (by norm_num)) (step_scale g.mesh h.positive p)
  apply (((b.rl.add b.lr).sub b.ll).sub b.rr).congr
  intro x
  exact (c x).cross _ _ _ _ _

end
end Theory.LoopBounds
