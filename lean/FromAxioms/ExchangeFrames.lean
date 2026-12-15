import FromAxioms.ExchangeGauge

/-!
# A scattering model in every frame fixing the radiated momentum

Rotate all the hard scalar momenta by the real null rotation. Both
source and exchange terms transform by the same change in polarization.
Gauge cancellation gives invariance of the complete amplitude, including
its regular part. This constructs TreePoles.Scattering for either spin.
-/
namespace FromAxioms.ScalarExchange
noncomputable section
open Forces (minkowski)
open Matrix hiding vec
open HigherSpin TreePoles QEDScattering Emission Filter Topology

def rotate (a b : ℝ) (x : Four) := Gauge.shiftFrame a b *ᵥ x

theorem vec_rotate (a b : ℝ) (x : Four) :
    vec (rotate a b x) = Gauge.act (Gauge.shiftFrame a b) (vec x) := by
  funext i
  simp [vec, rotate, Gauge.act, Matrix.mulVec, dotProduct]

theorem isometry (a b : ℝ) (x y : Four) :
    minkowski (rotate a b x) (rotate a b y) = minkowski x y := by
  apply Complex.ofReal_injective
  rw [← Emission.dot, ← Emission.dot, vec_rotate, vec_rotate, Gauge.mink_act_shiftFrame]

theorem boost_polarization (a b : ℝ) (x : Four) :
    mink (vec (rotate a b x)) pol =
      mink (vec x) (pol + ((a : ℂ) + b * Complex.I) • qUp) := by
  rw [vec_rotate]
  have he := Gauge.mink_act_shiftFrame (-a) (-b)
    (Gauge.act (Gauge.shiftFrame a b) (vec x)) Gauge.pol
  rw [← Gauge.act_mul, Gauge.shiftFrame_inv_left, Gauge.act_one, Gauge.act_shiftFrame_pol] at he
  rw [← show Gauge.pol = pol from rfl, ← show Gauge.qC = qUp from rfl, ← he]
  push_cast
  congr 1
  module

theorem light : vec Gauge.q = qUp := by
  funext i
  fin_cases i <;> simp [vec, Gauge.q, qUp, Forces.vec4_2, Forces.vec4_3]

theorem helicity : mink qUp pol = 0 ∧ mink pol pol = 0 := by
  norm_num [mink, qUp, pol, Forces.vec4_2, Forces.vec4_3]

namespace Model

def move (D : Model) (a b : ℝ) : Model := { D with p := fun i => rotate a b (D.p i) }

variable (D : Model) (a b : ℝ)

theorem move_P : (D.move a b).P = frame D.P a b :=
  funext fun i => vec_rotate a b (D.p i)

theorem move_K : (D.move a b).K = rotate a b D.K := by
  simp [K, move, rotate, Matrix.mulVec_sub]

theorem move_channel (h : D.Channel) (hq : D.q = Gauge.q) : (D.move a b).Channel := by
  refine ⟨?_, h.massive, ?_, h.null, ?_, ?_⟩
  · simp only [move, rotate, ← mulVec_add, h.balance]
  · intro i; simp only [move, isometry, h.shell]
  · intro i
    have he : rotate a b D.q = D.q := by rw [hq]; exact Gauge.shiftFrame_fixes_momentum a b
    have hs := isometry a b (D.p i) D.q
    rw [he] at hs
    exact hs.trans_ne (h.away i)
  · rw [D.move_K, isometry]
    exact h.off

theorem inverse_rotate (hq : D.q = Gauge.q) (x : Four) (s m t : ℝ) :
    inversePropagator (vec (rotate a b x)) D.Q s m t =
      inversePropagator (vec x) D.Q s m t := by
  have he : rotate a b (x + (s*t) • D.q) = rotate a b x + (s*t) • D.q := by
    rw [hq, rotate, mulVec_add, mulVec_smul, Gauge.shiftFrame_fixes_momentum]
    rfl
  rw [Q, inversePropagator, inversePropagator, ← shift, ← shift, ← he, vec_rotate,
    Gauge.mink_act_shiftFrame]


theorem move_denom (hq : D.q = Gauge.q) (s t : ℝ) :
    (D.move a b).denom s t = D.denom s t := by
  rw [denom, D.move_K]
  exact D.inverse_rotate a b hq D.K s D.M t

theorem move_hard (hq : D.q = Gauge.q) : (D.move a b).hard = D.hard := by
  rw [hard, D.move_denom a b hq]
  rfl

theorem covariance (hq : D.q = Gauge.q) {j : ℕ} {F F' : Vertex}
    (r : Rule j D.q pol F)
    (r' : Rule j D.q (pol + ((a : ℂ) + b * Complex.I) • D.Q) F') (t : ℝ) :
    (D.move a b).radiation F t = D.radiation F' t := by
  have hv (g m : ℝ) (x : Four) (s : ℝ) :
      F g m (rotate a b x) (rotate a b x + (s*t) • D.q) = F' g m x (x + (s*t) • D.q) := by
    rw [r, r', boost_polarization, Q, hq, light]
  have hi : (D.move a b).internal F t = D.internal F' t := by
    rw [internal, internal, D.move_denom a b hq, D.move_denom a b hq,
      middleVertex, middleVertex, move_K]
    simp only [move, hv]
  rw [attachments, attachments, tree, tree, hi]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [numerator, numerator, D.move_denom a b hq, legVertex, legVertex]
  change F _ _ (rotate a b (D.p i)) (rotate a b (D.p i) + (sign i*t) • D.q) *
      (D.left * D.right / D.denom (side i) t) /
        inversePropagator (vec (rotate a b (D.p i))) D.Q (sign i) (D.mass i) t = _
  rw [hv, D.inverse_rotate a b hq]
  rfl


def process (F : Vertex) (x y : ℝ) := (D.move x y).radiation F

/-- Package the actual response in the interface used to pass from
frame invariance to the constraints on external particles. -/
theorem scattering (h : D.Channel) (hq : D.q = Gauge.q) (hh : D.hard ≠ 0)
    {j : ℕ} {F : Vertex} (r : Rule j D.q pol F)
    (changeFrame : ∀ c : ℂ, ∃ F', Rule j D.q (pol + c • D.Q) F' ∧
      ∀ t : ℝ, t ≠ 0 → D.denom (-1) t ≠ 0 → D.radiation F' t = D.radiation F t) :
    Scattering j D.weights D.P D.hard (D.process F) := by
  have hQ : D.Q = qUp := by rw [Q, hq, light]
  refine ⟨hh, ?_, ?_⟩
  · intro x y
    obtain ⟨F',hr,he⟩ := changeFrame ((x : ℂ) + y * Complex.I)
    have hzero : D.move 0 0 = D := by simp [move, rotate, Gauge.shiftFrame_zero]
    filter_upwards [self_mem_nhdsWithin,
      (D.no_internal_pole h).filter_mono nhdsWithin_le_nhds] with t ht hd
    have ht' : 0 < t := ht
    rw [process, process, hzero, D.covariance x y hq r hr, he t ht'.ne' hd]
  · intro x y
    let E := D.move x y
    have hc := D.move_channel x y h hq
    have hP : frame D.P x y = E.P := (D.move_P x y).symm
    have hE : E.Q = qUp := hQ
    have hw : D.weights = E.weights := rfl
    have ha : D.hard = E.hard := (D.move_hard x y hq).symm
    rw [hP, ← hE, hw, ha]
    refine ⟨fun i => sign i, fun i => E.mass i, E.numerator F, E.internal F,
      E.kinematics hc, E.smooth F hc r, E.regular F hc r, E.residues F r, ?_⟩
    exact Eventually.of_forall fun t => congrFun (E.attachments F) t

theorem photon_scattering (h : D.Channel) (hq : D.q = Gauge.q) (hh : D.hard ≠ 0)
    (hc : D.Conserved) : Scattering 1 D.weights D.P D.hard (D.process (Emission.photon pol)) := by
  have he : mink D.Q pol = 0 := by rw [Q, hq, light]; exact helicity.1
  apply D.scattering h hq hh (vector_rule he)
  intro c
  exact ⟨_, vector_rule (D.shifted_null h he helicity.2 c).1,
    fun _ ht hd => D.gauge h hc ht hd pol c⟩

theorem graviton_scattering (h : D.Channel) (hq : D.q = Gauge.q) (hh : D.hard ≠ 0)
    (hu : D.Universal) : Scattering 2 D.weights D.P D.hard (D.process (Emission.gravity pol)) := by
  have he : mink D.Q pol = 0 := by rw [Q, hq, light]; exact helicity.1
  apply D.scattering h hq hh (metric_rule he helicity.2)
  intro c
  obtain ⟨he',ht'⟩ := D.shifted_null h he helicity.2 c
  exact ⟨_, metric_rule he' ht', fun _ ht hd => D.graviton_gauge h hu he helicity.2 ht hd c⟩

end Model

/-- Two explicit witnesses, with the charges and hard scattering
kinematics used in the nonzero residue calculations. -/
theorem examples :
    Scattering 1 electromagnetic.weights electromagnetic.P 1
      (electromagnetic.process (Emission.photon pol)) ∧
    Scattering 2 gravitational.weights gravitational.P 1
      (gravitational.process (Emission.gravity pol)) := by
  have hp := electromagnetic.photon_scattering (channel _) rfl
    ((hard _).trans_ne one_ne_zero) conserved
  have hg := gravitational.graviton_scattering (channel _) rfl
    ((hard _).trans_ne one_ne_zero) (fun _ => rfl)
  unfold electromagnetic gravitational at *
  rw [hard] at hp hg
  exact ⟨hp,hg⟩

end
end FromAxioms.ScalarExchange
