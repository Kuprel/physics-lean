import math.EventFlashSignal
import math.EventRadialSky

/-!
# Two probabilities that read a light interval

The negative position output at a normal axis gives a cosine
from two positive probabilities. A gate against the motion is
shorter than a half period. Therefore its two readings determine
both the vertical tide and the proper duration on a single branch.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Matrix Orbital Optics JacobiEvolution Coupled

namespace Normal

abbrev PairRead := ℝ × ℝ
def pair (p : Snapshot) : PairRead := (target p,p.2.position 1 1)
def cosine (p : PairRead) := response p.1 p.2
def phase (p : PairRead) := arccos (cosine p)
def strength (p : PairRead) := (Relational.cost p.1 - cosine p^2)/(1-cosine p^2)
def duration (p : PairRead) := phase p / √(strength p)

def gatePair (S : Site) (Q : Mat) (t : ℝ) := pair (Full.sample (S.experiment Q) t)

variable (S : Site) {Q : Mat} (o : Aligned Q)
include o

theorem cosine_at (t : ℝ) : cosine (gatePair S Q t) = cos (√S.vertical*t) := by
  let F := S.experiment Q
  have p := (mode S o).transfer (div_pos S.ha S.positive) t 1
  have a : D F t 1 1 = cos (√S.vertical*t) := by rw [p.2.2.2,one_apply_eq,mul_one,osc]
  change cosine (pair (Full.sample F t)) = _
  rw [Full.sample_eq]
  simp only [cosine,pair,target,response,encode,Relational.cost,log_exp,a]
  field_simp
  ring

theorem cost_at (t : ℝ) :
    Relational.cost (gatePair S Q t).1 =
      S.vertical+(1-S.vertical)*cos (√S.vertical*t)^2 := by
  change Relational.cost (target (Full.sample (S.experiment Q) t)) = _
  rw [read_signal S o,signal,sin_pi_div_two_sub,Relational.cost,log_exp]
  field_simp

theorem recover_gate {t : ℝ} (h : √S.vertical*t ∈ Ioo (0:ℝ) π) :
    phase (gatePair S Q t) = √S.vertical*t ∧ strength (gatePair S Q t) = S.vertical ∧
      duration (gatePair S Q t) = t := by
  have k : phase (gatePair S Q t) = √S.vertical*t := by
    rw [phase,cosine_at S o,arccos_cos h.1.le h.2.le]
  have u : 0 < 1-cos (√S.vertical*t)^2 := by
    rw [← sin_sq]
    exact sq_pos_of_pos (sin_pos_of_pos_of_lt_pi h.1 h.2)
  have v : strength (gatePair S Q t) = S.vertical := by
    rw [strength,cosine_at S o,cost_at S o,div_eq_iff u.ne']
    ring
  have n : 0 < S.vertical := div_pos S.ha S.positive
  exact ⟨k,v,by rw [duration,k,v,mul_div_cancel_left₀ _ (sqrt_pos.mpr n).ne']⟩

end Normal

namespace Optics.Flash
variable {G : Exterior} (F : Flash G)

theorem oscillator : √F.orbit.vertical = F.ω/F.clock := by
  rw [orbit,Site.vertical,G.site_q,sqrt_div (G.site F.x F.above).ha.le]
  rfl

theorem short_phase : √F.orbit.vertical*F.shorter < π := by
  have m := F.omega_pos
  have k := F.slower
  have c := F.clock_pos
  rw [F.oscillator,shorter]
  field_simp
  linarith

end Optics.Flash

namespace Radial.Factor
variable {G : Exterior} (U : Factor G) (F : Flash G) (h : U.small F)
    {Q : Mat} {δ : ℝ}

def counterPair (Q : Mat) (δ : ℝ) (j : ℕ) :=
  Normal.gatePair (U.site F h) Q (U.against F δ j)

theorem counter_phase (d : δ ∈ Icc (0:ℝ) (2*π)) (j : ℕ) :
    √F.orbit.vertical*U.against F δ j ∈ Ioo (0:ℝ) π := by
  have p := sqrt_pos.mpr (div_pos F.orbit.ha F.orbit.positive)
  obtain ⟨a,b⟩ := ((U.delays F d).2.1 j)
  exact ⟨mul_pos p a,(mul_lt_mul_of_pos_left b p).trans F.short_phase⟩

theorem counter_read (o : Normal.Aligned Q) (d : δ ∈ Icc (0:ℝ) (2*π)) (j : ℕ) :
    let p := U.counterPair F h Q δ j
    Normal.phase p = F.ω*(U.counter F).gap (2*π-δ) j ∧
      Normal.strength p = F.orbit.vertical ∧ Normal.duration p = U.against F δ j := by
  have g := U.counter_phase F d j
  rw [← U.vertical F h] at g
  have r := Normal.recover_gate _ o g
  rw [U.vertical,F.oscillator] at r
  refine ⟨r.1.trans ?_,r.2⟩
  rw [against,← mul_assoc,div_mul_cancel₀ _ F.clock_pos.ne']

end Radial.Factor
end
end Theory.EventGeometry.Spherical
