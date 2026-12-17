import FromAxioms.SectionDecay
import FromAxioms.SlicePath

/-!
# The ordered time tube in absolute coordinates

Relative to the origin, the first insertion has half a unit of
imaginary depth. Neighboring insertions have a full unit between them.
Reflecting one block therefore puts a full unit between the two blocks.
-/
namespace FromAxioms.TimeGaps
open SectionDecay SliceMaps SlicePath SliceRun
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open SliceChain (fill)
open HeatWords (domain)
open Complex
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t}

abbrev Points (k : ℕ) := Fin k → ℂ

def previous (p : ℂ) (z : Points k) (i : Fin k) : ℂ :=
  if h : 0 < i.val then z ⟨i.val-1,by omega⟩ else p

def gaps (p : ℂ) (z : Points k) : Points k := fun i => z i - previous p z i

theorem zero_gap (p : ℂ) (z : Points (k+1)) : gaps p z 0 = z 0 - p := by
  simp [gaps,previous]

theorem next_gap (p : ℂ) (z : Points (k+1)) (i : Fin k) :
    gaps p z i.succ = z i.succ - z i.castSucc := by
  unfold gaps previous
  rw [dif_pos (by simp)]
  rfl

theorem tail_gap (p : ℂ) (z : Points (k+1)) (i : Fin k) :
    gaps p z i.succ = gaps (z 0) (fun j : Fin k => z j.succ) i := by
  rw [next_gap,gaps,previous]
  by_cases h : 0 < i.val
  · rw [dif_pos h]
    exact congrArg (fun j => z i.succ - z j) (Fin.ext (by simp; omega))
  rw [dif_neg h]
  exact congrArg (fun j => z i.succ - z j) (Fin.ext (by simp; omega))

def sequence (z : Points k) (g : Profiles k) : Row :=
  List.ofFn fun i => (z i,SliceMaps.choose (g i))

theorem diff_list (p : ℂ) (z : Points k) (g : Profiles k) :
    path p (sequence z g) = sequence (gaps p z) g := by
  induction k generalizing p with
  | zero => simp [sequence,path]
  | succ k ih =>
    let Z : Points k := fun i => z i.succ
    let G : Profiles k := fun i => g i.succ
    rw [sequence,List.ofFn_succ,path,sequence,List.ofFn_succ,zero_gap]
    change _ :: path (z 0) (sequence Z G) = _ :: _
    rw [ih]
    simp only [sequence,Z,G,tail_gap p]

theorem decode (z : Points k) (g : Profiles k) :
    SliceRun.decode z (word some g) = sequence z g := by
  simp only [SliceRun.decode,word,List.map_ofFn,Function.comp_def,fill,sequence]

theorem origin {p : ℂ} {z : Points k} (h : gaps p z ∈ domain (Fin k)) (g : Profiles k) :
    Origin p (sequence z g) := by
  rw [Origin,diff_list,← decode]
  exact regular h _

theorem identify (A : Model ht) {p : ℂ} {z : Points k} (h : gaps p z ∈ domain (Fin k))
    (g : Profiles k) : ket A p (sequence z g) = operator A some h g := by
  rw [ket,diff_list,← decode,run_decode A h]
  rfl

def speed (i : Fin k) : ℝ := i.val + 1/2

def line (r : Times k) (w : ℂ) : Points k := fun i => r i + speed i * w
def positions (r : Times k) (y : ℝ) : Points k := line r (-(y:ℂ)*I)
def point (r : Times k) (y : ℝ) := gaps 0 (positions r y)

theorem re_im (r : Times k) (w : ℂ) :
    positions (r+w.re • speed) (-w.im) = line r w := by
  funext i
  apply Complex.ext <;> simp [positions,line]
  ring

theorem coord (r : Times k) (y : ℝ) (i : Fin k) :
    point r y i = if h : 0 < i.val then
      (r i:ℂ) - r ⟨i.val-1,by omega⟩ - y*I
    else (r i:ℂ) - (y/2:ℂ)*I := by
  simp only [point,gaps,previous,positions,line,speed]
  split_ifs with h
  · rw [Nat.cast_sub h]
    push_cast
    ring
  have p : i.val = 0 := by omega
  rw [p]
  push_cast
  ring

theorem depth (r : Times k) {y : ℝ} (p : 0 < y) (i : Fin k) :
    y/2 ≤ -(point r y i).im := by
  rw [coord]
  split_ifs <;> simp
  linarith

theorem below (r : Times k) {y : ℝ} (p : 0 < y) : point r y ∈ domain (Fin k) :=
  fun i => neg_pos.mp ((half_pos p).trans_le (depth r p i))

theorem bound (r : Times k) {y : ℝ} (p : 0 < y) (h : y ≤ 2) :
    1+‖point r y‖ ≤ 3*(1+‖r‖) := by
  suffices ‖point r y‖ ≤ 2*‖r‖+2 by linarith [norm_nonneg r]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [coord]
  split_ifs with a
  · refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    simp only [norm_real,norm_mul,norm_I,mul_one,Real.norm_eq_abs y,abs_of_pos p]
    linarith only [norm_le_pi_norm r i,norm_le_pi_norm r ⟨i.val-1,by omega⟩,h]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_real,norm_mul,norm_I,mul_one,norm_div,norm_ofNat,Real.norm_eq_abs y,abs_of_pos p]
  linarith only [norm_le_pi_norm r i,h,norm_nonneg r]

theorem continuous (y : ℝ) : Continuous (fun r : Times k => point r y) := by
  apply continuous_pi
  intro i
  simp only [coord]
  split_ifs <;> fun_prop

theorem analytic (r : Times k) : Differentiable ℂ (fun w => gaps 0 (line r w)) := by
  apply differentiable_pi.mpr
  intro i
  unfold gaps previous line
  split_ifs <;> fun_prop

end
end FromAxioms.TimeGaps
