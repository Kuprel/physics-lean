import FromAxioms.OrderCut
import FromAxioms.TimePlane

/-!
# A depth parameter for a single time gap

Keep all gaps except one at depth y. At the selected cut use an
independent depth δ. The velocity for changing y preserves the real
time order at that cut.
-/
namespace FromAxioms.OrderCut
open Filter Topology Complex Function
open TimeGaps (speed positions Points gaps)
open SectionDecay (Times)
open TimePlane (place)
open SharpAnalytic (tube)
open FiniteTube (axis)
open scoped ComplexConjugate
noncomputable section
variable (c : OrderCut)

def step (a : Fin c.size) : ℝ := if c.m < a.val then 1 else 0
def velocity : Times c.size := speed - c.step
def depths (y δ : ℝ) := y • c.velocity + δ • c.step

theorem same (y : ℝ) : c.depths y y = y • speed := by
  rw [depths,← smul_add,velocity,sub_add_cancel]

theorem adjacent : c.velocity c.i = c.velocity c.j := by
  simp only [velocity,Pi.sub_apply,speed,step,i_val,j_val,lt_self_iff_false,
    Nat.lt_succ_self,if_false,if_true,Nat.cast_add,Nat.cast_one]
  ring

theorem stable (t : Times c.size) (x : ℝ) :
    t + x • c.velocity ∈ c.region ↔ t ∈ c.region := by
  change t c.i + x*c.velocity c.i < t c.j + x*c.velocity c.j ↔ t c.i < t c.j
  rw [adjacent,add_lt_add_iff_right]

theorem ordered {y δ : ℝ} (p : 0 < y) (a : 0 < δ) : axis (c.depths y δ) ∈ tube c.size := by
  intro j
  change (gaps 0 (axis (c.depths y δ)) j).im < 0
  rw [gaps,TimeGaps.previous]
  split_ifs with h
  · let i : Fin c.size := ⟨j.val-1,by omega⟩
    suffices c.depths y δ i < c.depths y δ j by
      change (axis (c.depths y δ) j - axis (c.depths y δ) i).im < 0
      simp [axis]
      linarith
    have v : (i.val:ℝ) = (j.val:ℝ)-1 := by
      change ((j.val-1:ℕ):ℝ) = _
      rw [Nat.cast_sub h,Nat.cast_one]
    simp only [depths,velocity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      speed,v,step]
    have ij : i.val < j.val := Nat.sub_lt h one_pos
    split_ifs <;> first | omega | linarith
  have b : j.val = 0 := by omega
  simp [axis,depths,velocity,speed,step,b]
  linarith

def line (t : Times c.size) (δ : ℝ) (w : ℂ) : Points c.size :=
  fun i => (t i:ℂ) + c.velocity i*w - δ*c.step i*I

theorem line_diff (t : Times c.size) (δ : ℝ) : Differentiable ℂ (c.line t δ) := by
  refine differentiable_pi.mpr fun i => ?_
  unfold line
  fun_prop

theorem line_apply (t : Times c.size) (δ : ℝ) (w : ℂ) :
    place (t+w.re • c.velocity) (c.depths (-w.im) δ) = c.line t δ w := by
  funext i
  apply Complex.ext <;> simp [line,depths] <;> ring

def offset (y δ : ℝ) : ℂ := ((y:ℂ)-δ)*I

theorem at_left (t : Times c.size) (y δ : ℝ) (i : Fin (c.m+1)) :
    place t (c.depths y δ) (i.castAdd (c.n+1)) = positions t y (i.castAdd (c.n+1)) := by
  have e : ¬ c.m < i.val := by omega
  rw [← TimePlane.positions]
  simp [place,depths,velocity,step,e]

theorem at_right (t : Times c.size) (y δ : ℝ) (i : Fin (c.n+1)) :
    place t (c.depths y δ) (i.natAdd (c.m+1)) =
      positions t y (i.natAdd (c.m+1)) + offset y δ := by
  have e : c.m < (i.natAdd (c.m+1)).val := by rw [Fin.val_natAdd]; omega
  rw [← TimePlane.positions]
  simp only [place,depths,velocity,step,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,if_pos e,offset,ofReal_add,ofReal_mul,ofReal_sub,ofReal_one]
  ring

def central (t : Times c.size) (δ : ℝ) : ℂ := (t c.j:ℂ) - t c.i - δ*I

@[simp] theorem central_im (t : Times c.size) (δ : ℝ) : (c.central t δ).im = -δ := by
  simp [central]

theorem central_eq (t : Times c.size) (y δ : ℝ) :
    positions (c.right t) y 0 + offset y δ - conj (positions (c.left t) y 0) = c.central t δ := by
  simp only [positions,TimeGaps.line,speed,left_zero,right_zero,Fin.val_zero,Nat.cast_zero,
    ofReal_add,ofReal_div,ofReal_one,ofReal_ofNat,ofReal_zero,offset,central,map_add,
    map_neg,map_mul,map_div₀,map_one,map_zero,map_ofNat,conj_ofReal,conj_I]
  ring

end
end FromAxioms.OrderCut
