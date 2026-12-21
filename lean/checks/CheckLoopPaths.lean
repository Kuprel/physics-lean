import checks.CheckLoopSeed
import CheckSideMirror

/-!
# Rectangles as products of open Wilson lines

The observable uses the defining representation in the public Wilson
action. The paths can wrap. We record covariance at both endpoints,
translation invariance, interchange of the side lengths and normalization.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

attribute [local instance] Mirror.periodic_prob
variable {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (x : Site l) (i j : Axis) (r t : ℕ)

def disp (l : ℕ+) (i : Axis) (n : ℕ) := n • unitStep l i

theorem disp_zero : disp l i 0 = 0 := zero_smul _ _
theorem disp_one : disp l i 1 = unitStep l i := one_smul _ _

attribute [local simp] disp_zero disp_one

theorem disp_add : disp l i (r+t) = disp l i r + disp l i t := add_smul _ _ _

def line (U : Configuration g l) (x : Site l) (i : Axis) : ℕ → g.image
  | 0 => 1
  | n+1 => line U x i n * U (x+disp l i n,i)

theorem line_one : line U x i 1 = U (x,i) := by simp [line]

theorem line_add : line U x i (r+t) = line U x i r * line U (x+disp l i r) i t := by
  induction t with
  | zero => simp [line]
  | succ k ih => rw [← Nat.add_assoc,line,ih,line,disp_add,add_assoc,mul_assoc]

theorem line_cont : Continuous (fun V : Configuration g l => line V x i r) := by
  induction r with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul (continuous_apply _)

/-- A path of height t over the base from x to x + r eᵢ. -/
def arch := line U x j t * (line U (x+disp l j t) i r * (line U (x+disp l i r) j t)⁻¹)

theorem arch_cont : Continuous (fun V : Configuration g l => arch V x i j r t) :=
  (line_cont _ _ _).mul ((line_cont _ _ _).mul (line_cont _ _ _).inv)

def rectangle := (colour g).trace (arch U x i j r t * (line U x i r)⁻¹)

theorem rectangle_cont : Continuous (fun V : Configuration g l => rectangle V x i j r t) :=
  (colour g).cont_trace.comp ((arch_cont _ _ _ _ _).mul (line_cont _ _ _).inv)

theorem rectangle_swap : rectangle U x j i t r = rectangle U x i j r t := by
  unfold rectangle arch
  rw [← (colour g).inverse (line U x j t * _ * _)]
  simp only [mul_inv_rev,inv_inv,mul_assoc]

theorem rectangle_one :
    rectangle U x i j 1 1 = (colour g).trace (plaquette U x i j) := by
  rw [← rectangle_swap]
  simp only [rectangle,arch,line_one,disp_one,YangMills.plaquette,single_site,mul_assoc]

theorem rectangle_zero : rectangle U x i j r 0 = 1 := by
  simp [rectangle,arch,line,(colour g).identity]

def turn (k : Site l → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => k e.1 * (U e * (k (e.1+unitStep l e.2))⁻¹)

theorem line_turn (k : Site l → g.image) :
    line (turn k U) x i t = k x * (line U x i t * (k (x+disp l i t))⁻¹) := by
  induction t with
  | zero => simp [line]
  | succ t ih =>
    rw [line,line,ih,disp_add,disp_one,← add_assoc]
    simp only [turn,mul_assoc,inv_mul_cancel_left]

theorem rectangle_turn (k : Site l → g.image) :
    rectangle (turn k U) x i j r t = rectangle U x i j r t := by
  unfold rectangle
  rw [← (colour g).invariant (k x) (arch U x i j r t * (line U x i r)⁻¹)]
  simp only [arch,line_turn,add_right_comm x (disp l j t) (disp l i r),mul_inv_rev,inv_inv,
    mul_assoc,inv_mul_cancel_left]

theorem energy_turn (k : Site l → g.image) : wilsonEnergy (turn k U) = wilsonEnergy U := by
  rw [Mirror.energy,Mirror.energy]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [cost,← rectangle_one,rectangle_turn]

theorem line_shift (b : Site l) :
    line (shifted g b U) x i r = line U (x+b) i r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [line,line,ih]
    exact congrArg (line U (x+b) i k * ·) (congrArg (fun y => U (y,i)) (add_right_comm _ _ _))

theorem rectangle_shift (b : Site l) :
    rectangle (shifted g b U) x i j r t = rectangle U (x+b) i j r t := by
  simp only [rectangle,arch,line_shift,add_right_comm x (disp l i r) b,add_right_comm x (disp l j t) b]

open SideMirror

theorem disp_perm (σ : Equiv.Perm Axis) :
    sites σ l (x+disp l i r) = sites σ l x + disp l (σ i) r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [disp_add,disp_add,disp_one,disp_one,← add_assoc,← add_assoc,← single_site,← single_site,
      sites_step,ih]

theorem line_perm (σ : Equiv.Perm Axis) :
    line (links σ g l U) x i r = line U (sites σ l x) (σ i) r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [line,line,ih]
    exact congrArg (line U (sites σ l x) (σ i) k * ·)
      (congrArg (fun y => U (y,σ i)) (disp_perm x i k σ))

theorem rectangle_perm (σ : Equiv.Perm Axis) :
    rectangle (links σ g l U) x i j r t = rectangle U (sites σ l x) (σ i) (σ j) r t := by
  simp only [rectangle,arch,line_perm,disp_perm]

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

def W (l : ℕ+) (i : Axis) (r t : ℕ) :=
  ∫ V, rectangle V 0 i timeAxis r t ∂wilsonLaw g l β ν

theorem at_origin : (∫ V, rectangle V x i timeAxis r t ∂wilsonLaw g l β ν) = W ν β l i r t := by
  unfold W
  have e := integral_map (μ := wilsonLaw g l β ν) (shift_law ν x β).measurable.aemeasurable
    (rectangle_cont (g:=g) (0:Site l) i timeAxis r t).aestronglyMeasurable
  rw [(shift_law ν x β).map_eq] at e
  simpa only [rectangle_shift,zero_add] using e.symm

theorem symmetry (l : ℕ+) : W ν β l i t r = W ν β l i r t := by
  let σ := Equiv.swap i timeAxis
  have e := integral_map (μ := wilsonLaw g l β ν) (links_law σ ν β l).measurable.aemeasurable
    (rectangle_cont (g:=g) (0:Site l) i timeAxis r t).aestronglyMeasurable
  rw [(links_law σ ν β l).map_eq] at e
  have z : sites σ l 0 = 0 := rfl
  simp only [rectangle_perm,z,σ,Equiv.swap_apply_left,Equiv.swap_apply_right,
    rectangle_swap _ _ i timeAxis t r] at e
  exact e.symm

omit [ν.IsHaarMeasure] in
theorem zero_height (l : ℕ+) : W ν β l i r 0 = 1 := by
  simp [W,rectangle_zero]

theorem uniform_seed {ε : ℝ} (p : 0 < ε) (q : i < timeAxis) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ+, 1-ε ≤ W ν b n i 1 1 := by
  filter_upwards [uniform_face ν p] with b u
  intro n
  have h := u n ⟨(i,timeAxis),q⟩
  have v : Integrable (fun U => rectangle U (0:Site n) i timeAxis 1 1) (wilsonLaw g n b ν) :=
    (rectangle_cont _ _ _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [cost,← rectangle_one] at h
  rw [integral_sub (integrable_const _) v,integral_const,probReal_univ,one_smul] at h
  unfold W
  linarith only [h]

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.disp
#print axioms WilsonPublicCheck.Creutz.disp_zero
#print axioms WilsonPublicCheck.Creutz.disp_one
#print axioms WilsonPublicCheck.Creutz.disp_add
#print axioms WilsonPublicCheck.Creutz.line
#print axioms WilsonPublicCheck.Creutz.line_one
#print axioms WilsonPublicCheck.Creutz.line_add
#print axioms WilsonPublicCheck.Creutz.line_cont
#print axioms WilsonPublicCheck.Creutz.arch
#print axioms WilsonPublicCheck.Creutz.arch_cont
#print axioms WilsonPublicCheck.Creutz.rectangle
#print axioms WilsonPublicCheck.Creutz.rectangle_cont
#print axioms WilsonPublicCheck.Creutz.rectangle_swap
#print axioms WilsonPublicCheck.Creutz.rectangle_one
#print axioms WilsonPublicCheck.Creutz.rectangle_zero
#print axioms WilsonPublicCheck.Creutz.turn
#print axioms WilsonPublicCheck.Creutz.line_turn
#print axioms WilsonPublicCheck.Creutz.rectangle_turn
#print axioms WilsonPublicCheck.Creutz.energy_turn
#print axioms WilsonPublicCheck.Creutz.line_shift
#print axioms WilsonPublicCheck.Creutz.rectangle_shift
#print axioms WilsonPublicCheck.Creutz.disp_perm
#print axioms WilsonPublicCheck.Creutz.line_perm
#print axioms WilsonPublicCheck.Creutz.rectangle_perm
#print axioms WilsonPublicCheck.Creutz.W
#print axioms WilsonPublicCheck.Creutz.at_origin
#print axioms WilsonPublicCheck.Creutz.symmetry
#print axioms WilsonPublicCheck.Creutz.zero_height
#print axioms WilsonPublicCheck.Creutz.uniform_seed
