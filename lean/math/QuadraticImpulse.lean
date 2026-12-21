import math.QuadraticKick
import math.QuadraticSpeed
import math.QuadraticSerial
import math.QuadraticCyclic

/-!
# Producing every rotation word with one smooth source

First obtain the strong limit for a single field. Unitarity lets the
input vary in norm, so we can pass to any finite product. At each
finite stage a single compact smooth source realizes the product.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies CyclicDictionary Filter Topology
open PacketFamily (Stationary Act)
open scoped InnerProductSpace

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {t : ℂ} {x : I → H} {f : Prep I → K} {α : Act I}
  (m : Model t x f) (h : Stationary α x)

def width (n : ℕ) : Set.Ioi (0:ℝ) := ⟨1/((n:ℝ)+1),by rw [Set.mem_Ioi]; positivity⟩

def shortPulse (j : Test I) (n : ℕ) : Pulse I := (j.1.kick j.2).compress (width n).property

theorem Model.kick_limit (j : Test I) (y : K) :
    Tendsto (fun n => m.scatter h (shortPulse j n) y) atTop (𝓝 (m.observe j y)) := by
  have a : Tendsto width atTop (comap (fun ε : Set.Ioi (0:ℝ) => ε.val) (𝓝 0)) :=
    tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have d := (m.sudden (j.1.kick j.2) h (j.1.support j.2) y).comp a
  rw [m.frozen] at d
  exact d

theorem Model.kick_moving (j : Test I) {v : ℕ → K} {y : K} (a : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => m.scatter h (shortPulse j n) (v n)) atTop (𝓝 (m.observe j y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [Metric.tendsto_nhds.mp a _ (half_pos e),
    Metric.tendsto_nhds.mp (m.kick_limit h j y) _ (half_pos e)] with n hn hb
  refine (dist_triangle _ (m.scatter h (shortPulse j n) y) _).trans_lt ?_
  rw [(m.scatter h (shortPulse j n)).isometry.dist_eq]
  exact (add_lt_add hn hb).trans_eq (add_halves _)

def quiet (I : Type) : Pulse I := ⟨0,Fin.elim0,CompactDrive.silent _⟩

theorem Model.quiet (y : K) : m.scatter h (QuadraticWords.quiet I) y = y := by
  rw [m.at_radius _ _ (R := 0) (fun _ _ => rfl),neg_zero]
  exact (m.system _).initial _ _

def experiment (α : Act I) (n : ℕ) : List (Test I) → Pulse I
  | [] => quiet I
  | j :: w => Pulse.serial α (shortPulse j n) (experiment α n w)

theorem Model.prepare (w : List (Test I)) (y : K) :
    Tendsto (fun n => m.scatter h (experiment α n w) y) atTop (𝓝 (word m.observe y w)) := by
  induction w with
  | nil =>
    simp only [experiment,m.quiet,word]
    exact tendsto_const_nhds
  | cons j w ih =>
    simp only [experiment,m.serial,word]
    exact m.kick_moving h j ih

theorem Model.readings (w : List (Test I)) :
    Tendsto (fun n => m.response h (experiment α n w)) atTop
      (𝓝 (CyclicDictionary.response m.observe (f vac) w)) :=
  tendsto_const_nhds.inner (𝕜 := ℂ) (m.prepare h w (f vac))

theorem Model.scattering_total :
    CyclicIsometry.Total (fun J => m.scatter h J (f vac)) := by
  intro y a
  apply m.cyclic
  intro w
  exact tendsto_nhds_unique ((m.prepare h w (f vac)).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := y))) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (a (experiment α n w)).symm))

end
end Theory.QuadraticWords
