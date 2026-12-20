import math.EventFlashForecast
import math.EventFlashNumbers

/-!
# A prediction expressed entirely as quantum probabilities

An arrival selects the start of a new preparation. The next arrival
in that same direction selects the end of the comparison. No time
reading, angular size, flash radius or source phase enters the
predicted windows. The geodesic model specifies the triggering
events, not the light intensity or probability of detecting a flash.
-/
namespace Theory.EventGeometry.Spherical.Optics.Flash
noncomputable section
open Real Set Filter Topology Orbital JacobiEvolution.Coupled

variable {G : Exterior} {E : Type*} {P : E → Snapshot} {i j : E}
  {Q B : Mat} {t d : ℝ} (F : Flash G)

def gated (B : Mat) (u : ℕ → ℝ) (k : ℕ) :=
  Normal.target (Full.sample (F.orbit.experiment B) (u k))

def forward (B : Mat) (d : ℝ) := F.gated B (F.withMotion d)
def backward (B : Mat) (d : ℝ) := F.gated B (F.against d)

def Predictions (B : Mat) (d : ℝ) :=
  StrictMono (F.forward B d) ∧ StrictMono (F.backward B d) ∧
  (∀ k ≥ 1, F.forward B d k ∈ Ioo 0.905 0.978 ∧ F.backward B d k ∈ Ioo 0.341 0.420) ∧
  (∀ k ≥ 3, F.forward B d k ∈ Ioo 0.965 0.978 ∧ F.backward B d k ∈ Ioo 0.396 0.420)

theorem gated_eq (a : Normal.Aligned B) (u : ℕ → ℝ) :
    F.gated B u = Normal.signal F.orbit.vertical ∘ u :=
  funext (fun k => Normal.read_signal _ a (u k))

theorem gate_limit (a : Normal.Aligned B) {u : ℕ → ℝ} {b : ℝ} (h : Spacing u b) :
    Tendsto (F.gated B u) atTop (𝓝 (Normal.signal F.orbit.vertical b)) := by
  rw [F.gated_eq a]
  exact (show Continuous (Normal.signal F.orbit.vertical) by
    unfold Normal.signal; fun_prop).continuousAt.tendsto.comp h.2.2

theorem gates (z : F.Forecast d) (o : Normal.Aligned B)
    (l : 0.0020549 ≤ F.orbit.vertical) (r : F.orbit.vertical ≤ 0.0020603) :
    F.Predictions B d := by
  obtain ⟨a,b,u,w,y,n⟩ := z
  have m := Normal.signal_strict l r
  have p (k : ℕ) : F.withMotion d k ∈ Icc 0 33.03 :=
    ⟨(a.1 k).1.le,((a.1 k).2.trans u.2).le⟩
  have q (k : ℕ) : F.against d k ∈ Icc 0 33.03 :=
    ⟨(b.1 k).1.le,((b.1 k).2.trans (w.2.trans (by norm_num))).le⟩
  rw [Predictions,forward,backward,F.gated_eq o,F.gated_eq o]
  exact ⟨fun _ _ h => m (p _) (p _) (a.2.1 h),fun _ _ h => m (q _) (q _) (b.2.1 h),
    fun k h => ⟨Normal.with_early l r (y k h).1,Normal.against_early l r (y k h).2⟩,
    fun k h => ⟨Normal.with_late l r (n k h).1,Normal.against_late l r (n k h).2⟩⟩

theorem quantum (f : Fits P G) (n : G.Dominant)
    (a : Forty.first.mid.Covers (P i)) (b : Forty.second.mid.Covers (P j))
    (o : Normal.Aligned Q)
    (c : Normal.Close (Normal.zero (Full.sample (F.orbit.experiment Q) t)))
    (e : Normal.Close (Normal.shift (Full.sample (F.orbit.experiment Q) t)))
    (h : d ∈ Icc 0 (2*π)) (v : Normal.Aligned B) : F.Predictions B d := by
  obtain ⟨l,r⟩ := (Normal.law F.orbit o t).tide_window c e
  exact F.gates (F.forecast f n a b o c e h) v l r

theorem quantum_from_tables (f : Fits P G) (n : G.Dominant)
    {l : Reading Forty.first.mid} {r : Reading Forty.second.mid}
    (a : l.Matches (P i)) (b : r.Matches (P j))
    (o : Normal.Aligned Q)
    (c : Normal.Close (Normal.zero (Full.sample (F.orbit.experiment Q) t)))
    (e : Normal.Close (Normal.shift (Full.sample (F.orbit.experiment Q) t)))
    (h : d ∈ Icc 0 (2*π)) (v : Normal.Aligned B) : F.Predictions B d :=
  F.quantum f n (f.covers_record a) (f.covers_record b) o c e h v

theorem separation (z : F.Predictions B d) {k j : ℕ} (a : 3 ≤ k) (b : 1 ≤ j) :
    0.545 < F.forward B d k - F.backward B d j := by
  linarith only [(z.2.2.2 k a).1.1,(z.2.2.1 j b).2.2]

end
end Theory.EventGeometry.Spherical.Optics.Flash
