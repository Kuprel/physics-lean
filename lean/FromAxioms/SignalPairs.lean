import FromAxioms.SignalEdge

/-!
# The three disconnected pairings at positive imaginary depth

Inside each pair, only the difference of its two velocities matters.
Translation invariance puts the two-point factors on the same analytic
line as their slots in the four-point moment.
-/
namespace FromAxioms.SignalPairs
open SignalEdge (E motion W)
open SignalLaw (Law)
open SectionDecay (Tests Times)
open TimeGaps (speed)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open BulkDistribution (Test)
open SchwartzMoves (move)
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht)

abbrev Index := Fin 4
def pair {α : Type*} (F : Fin 4 → α) (i j : Index) : Fin 2 → α := ![F i,F j]
def rate (i j : Index) := speed j-speed i

theorem positive {i j : Index} (h : i < j) : 0 < rate i j := by
  have p : (i.val : ℝ) < j.val := Nat.cast_lt.mpr h
  unfold rate speed
  linarith

def fourth (u : ℂ) (v : Index → Index → ℂ) :=
  u - v 0 1 * v 2 3 - v 0 2 * v 1 3 - v 0 3 * v 1 2

def connected (F : Tests 4) :=
  fourth (TimeBoost.form A 4 F) (fun i j => TimeBoost.form A 2 (pair F i j))

def depth (F : Tests 4) (z : ℂ) :=
  fourth (E A F z) (fun i j => E A (pair F i j) (rate i j*z))

theorem common (F : Tests k) (s : ℝ) :
    TimeBoost.form A k (TimeShift.tests (fun _ => s) F) = TimeBoost.form A k F := by
  rw [TimeBoost.read,TimeBoost.read,← TimeShift.invariant A (List.ofFn F) s,List.map_ofFn]
  rfl

theorem shift (F : Tests 4) (i j : Index) (x : ℝ) :
    W A (pair F i j) (rate i j*x) = TimeBoost.form A 2 (pair (motion F x) i j) := by
  let s := x*speed i - rate i j*x/2
  rw [W,← common A (motion (pair F i j) _) s]
  congr 1
  funext l
  ext z
  change pair F i j l (z - (s,0) - ((rate i j*x)*speed l,0)) = _
  rw [sub_sub]
  have a : ((s,0) : BulkDistribution.Plane) + ((rate i j*x)*speed l,0) =
      (x*pair (@speed 4) i j l,0) := by
    ext <;> fin_cases l <;> simp [s,pair,rate,speed] <;> ring
  rw [a]
  fin_cases l <;> rfl

theorem law (F : Tests 4) :
    Law (depth A F) (fun x => connected A (motion F x)) := by
  have h (i j : Index) (p : i < j) : Law
      (fun z => E A (pair F i j) (rate i j*z))
      (fun x => TimeBoost.form A 2 (pair (motion F x) i j)) := by
    simp_rw [← shift]
    exact (SignalEdge.law A _).scale (positive p)
  exact (((SignalEdge.law A F).sub ((h 0 1 (by decide)).mul (h 2 3 (by decide)))).sub
    ((h 0 2 (by decide)).mul (h 1 3 (by decide)))).sub
    ((h 0 3 (by decide)).mul (h 1 2 (by decide)))

theorem vanish (a : ∀ F, connected A F = 0) (F : Tests 4) {z : ℂ} (p : z.im < 0) :
    depth A F z = 0 := (law A F).zero (fun x => a (motion F x)) p

end
end FromAxioms.SignalPairs
