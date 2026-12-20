import math.EventSpanBudget
import math.EventTwelveProbabilities

/-!
# What an eight-entry station report constrains

A station is eligible if its first phase gives a strict branch
margin at some positive lower bound on the relative orbital
rate. Two short gates and two long gates then approximate the
critical angle without measuring the intervening comparisons.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology Sparse

def Eligible (p : Pairs) {G : Exterior} (F : Flash G) :=
  ∃ t : ℝ, 0 < t ∧ t < spinRatio F ∧ branch (firstTurn p) t

abbrev Extra := Normal.PairRead × Normal.PairRead
abbrev Local := Sparse.Mark × Extra

def packet (p : Pairs) (z : Extra) (j : ℕ) : Local := (sample p j,z)
def budgetAt (a : Local) (j : ℕ) := value a.1.2 a.2.1 a.2.2 j
def start (a : Local) := Normal.phase a.1.1/(2*π)

def permits (a : Local) (j : ℕ) (t : ℝ) :=
  0 < j ∧ 0 < t ∧ t^2 < (compute a.1 j).bottom ∧ branch (start a) t

def range (a : Local) (j : ℕ) (t : ℝ) :=
  Ioc (budgetAt a j) (budgetAt a j+precision (start a) t/j)

def Tracks {G : Exterior} (U : Factor G) (F : Flash G) (p : Pairs) (z : Extra) (j : ℕ) :=
  Recorded p U F 0 ∧ Observed z.1 U F j ∧ Observed z.2 U F (j+1)

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs} {j : ℕ} {t : ℝ} {z : Extra}

theorem angle (h : Tracks U F p z j) (d : permits (packet p z j) j t) :
    missing U F ∈ range (packet p z j) j t := by
  obtain ⟨k,x,y,b⟩ := d
  change t^2 < (measured p j).bottom at y
  rw [reduced h.1] at y
  have u : t^2 < floorSq p j := lt_trans y (sub_lt_sub_left (div_lt_div_of_pos_right
    (lt_add_one (allowance p)) (by positivity : 0 < (j:ℝ)^2)) _)
  have m : t ≤ spinRatio F := le_of_sq_le_sq (u.le.trans (h.1.interval k).1)
    (zero_lt_one.trans (faster F)).le
  obtain ⟨v,w⟩ := finite h.1 x m b k h.2.1 h.2.2
  exact ⟨sub_pos.mp v,sub_le_iff_le_add'.mp w⟩

def longRead (U : Factor G) (F : Flash G) (h : U.small F) (j : ℕ) : Extra :=
  (read U F h 1 j,read U F h 1 (j+1))

theorem exists_gates (h : Recorded p U F 0) (j : ℕ) :
    Tracks U F p (longRead U F h.small j) j :=
  ⟨h,⟨h.small,1,Normal.aligned_one,rfl⟩,⟨h.small,1,Normal.aligned_one,rfl⟩⟩

def actual (h : Recorded p U F 0) (j : ℕ) := packet p (longRead U F h.small j) j

theorem fits (h : Recorded p U F 0) (e : Eligible p F) (V : Set ℝ) (w : V ∈ 𝓝 (missing U F)) :
    ∃ t, ∀ᶠ j in atTop, permits (actual h j) j t ∧ range (actual h j) j t ⊆ V := by
  obtain ⟨u,x,y,b⟩ := e
  have v := pow_lt_pow_left₀ y x.le (show 2 ≠ 0 by decide)
  have k : Tendsto (fun j => budgetAt (actual h j) j) atTop (𝓝 (missing U F)) :=
    converges h x y.le b (z:=read U F h.small 1) (fun _ => ⟨_,_,Normal.aligned_one,rfl⟩)
  have g := k.add (tendsto_const_div_atTop_nhds_zero_nat (precision (firstTurn p) u))
  rw [add_zero] at g
  obtain ⟨a,c,l,r⟩ := mem_nhds_iff_exists_Ioo_subset.mp w
  refine ⟨u,?_⟩
  filter_upwards [eventually_gt_atTop 0,(bottom_limit h).eventually_const_lt v,
    k.eventually_const_lt l.1,g.eventually_lt_const l.2] with j n d i o
  exact ⟨⟨n,x,d,b⟩,fun _ z => r ⟨i.trans z.1,z.2.trans_lt o⟩⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
