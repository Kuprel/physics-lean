import math.EventEntropyTail
import math.EventEntropyJumps

/-!
# Distinguishing prescriptions by clock tables

Keeping the same finite memories and unitary exchange, both
choices admit calibrated two-clock surveys. The spectra make
strictly different predictions at every finite step.
-/
namespace Theory.EventGeometry.Entropy.Register
noncomputable section
open Real Set Filter Topology

variable {G : ℝ} {b : ℕ} (a : 1 < b)

def displays (P : Survey) (L : Ladder G) (a : 1 < b) :=
  Accepted G P ∧ (∀ n, massOf G (P n) = L.mass n) ∧
    (∀ n, areaOf (P n)/G = L.units n) ∧ wave G P = L.light ∧
    Tendsto (fun n : ℕ => (n:ℝ)*log b / (areaOf (P n)/G)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun n => (∑ k ∈ Finset.Ico 0 n, log ((process a).odds k))/(areaOf (P n)/G))
        atTop (𝓝 (1/4))

theorem display (L : Ladder G) (v : (process a).Agrees L.light) :
    ∃ P : Survey, displays P L a := by
  obtain ⟨P,t,h,r⟩ := obtain_tables L
  rw [← r] at v
  refine ⟨P,t,h,fun n => ?_,r,?_,t.predicted (process a) v⟩
  · rw [(t.decoded n).2,h]; rfl
  apply (t.state_count (process a) v).congr
  intro n
  change (process a).entropy n / _ = _
  rw [entropy]

theorem log_correction (L : Ladder G) (e : ∀ n, (process a).net n * L.light n = 1) :
    ∃ C, ∀ n : ℕ, 0 ≤ (process a).entropy n -
      (L.units n / 4 + log b / 4 * log (L.units n) - C) ∧
      (process a).entropy n - (L.units n / 4 + log b / 4 * log (L.units n) - C)
        ≤ (log b)^2/L.units n := by
  obtain ⟨C,_,u⟩ := constant a L (fun n => (adjacent L a n).mp (e n))
  refine ⟨C,fun n => ?_⟩
  obtain ⟨i,j⟩ := u n
  rw [residual] at i j
  rw [bound] at j
  change 0 ≤ log (states b n) - _ ∧ log (states b n) - _ ≤ _
  constructor <;> linarith only [i,j]

theorem accurate (L : Ladder G) (h : pairs L b) (n : ℕ) :
    (process a).entropy n = L.units n / 4 - L.units 0 / 4 := by
  rw [entropy,(characterize L a).mp h n]
  ring

theorem observable (g : 0 < G) {m : ℝ} (p : 0 < m) :
    ∃ P Q : Survey, displays P (series g a p) a ∧
      (∀ n, (process a).net n * wave G P n = 1) ∧
      (∃ L : Ladder G, displays Q L a ∧ pairs L b) ∧
      (∀ n, (process a).net n * wave G Q n < 1) ∧
      (∀ n, step (fun i => areaOf (P i)/G) n < step (fun i => areaOf (Q i)/G) n) := by
  let R := series g a p
  have k (n) : (process a).net n * R.light n = 1 := (adjacent R a n).mpr (fixed g a p n)
  have v : (process a).Agrees R.light := tendsto_const_nhds.congr fun n => (k n).symm
  obtain ⟨P,x⟩ := display a R v
  obtain ⟨L,t,_⟩ := exists_units g a
  obtain ⟨Q,y⟩ := display a L (compatible L a t)
  refine ⟨P,Q,x,fun n => by rw [x.2.2.2.1]; exact k n,⟨L,y,t⟩,fun n => ?_,fun n => ?_⟩
  · rw [y.2.2.2.1]
    exact (separated L a t n).2
  have w := (L.correct n).trans ((increments L a).mp t n)
  have d := R.correct n
  rw [(adjacent R a n).mp (k n)] at d
  have s := R.gap_pos n
  rw [step,x.2.2.1,x.2.2.1,step,y.2.2.1,y.2.2.1]
  change step R.units n < step L.units n
  linarith only [w,d,show 0 < 4*π*G*R.gap n^2 by positivity]

end
end Theory.EventGeometry.Entropy.Register
