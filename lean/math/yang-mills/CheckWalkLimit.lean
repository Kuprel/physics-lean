import CheckBareDecay
import CheckBands
import CheckCutoff
import math.WilsonWalkScale

/-!
# A restriction on bare adjoint transport of the energy signal

Even a fixed polynomial amplification of a bounded color source
cannot carry the observed correlation at fixed separation. This
addresses powers of covariant averaging, without identifying
them with the physical transfer operator.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonWalk YM.Lattice YM.Wilson
open YangMills Wilson Wilson.ObservablePhases Reflected
open Blocking
open scoped Classical

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def meshCount (b : ℕ × ℕ) := (M.run.family.denominator b.2).val

def nativeSide (b : ℕ × ℕ) : Side :=
  M.run.family.period (M.data.periods b.1) * M.run.family.denominator b.2

def walkingState (b : ℕ × ℕ) :=
  rawState G.val.core (M.nativeSide b) (M.run.family.beta b.2 (M.data.periods b.1))

abbrev ColorField (b : ℕ × ℕ) :=
  YM.Lattice.Site (M.nativeSide b) → C(Config G.val.core (M.nativeSide b),G.val.core.Color)

def SliceSource {b : ℕ × ℕ} (f : M.ColorField b) :=
  (∀ x U, ‖f x U‖ ≤ 1) ∧ (∀ x, 0 < height x → ∀ U, f x U = 0)

def transportedNorm (b : ℕ × ℕ) (f : M.ColorField b) (n : ℕ)
    (x : YM.Lattice.Site (M.nativeSide b)) :=
  (M.walkingState b).mean (fieldNorm f (smooth_color G.val.core _) n x)

theorem walk_small (k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ (f : M.ColorField b), M.SliceSource f →
      ∀ n x, M.meshCount b ≤ height x →
        (M.meshCount b : ℝ)^k * M.transportedNorm b f n x < ε := by
  have s := GaugeGroup.coreSimple G.property
  obtain ⟨R,r,a,q,h⟩ := bare_decay s
  have t := (admissible_slope M.matching.admissible).walk_eventually
    M.run.family.denominatorStrict (YM.Gauge.slopeConstant_pos s) q k p
  apply eventually_curry_iff.mpr
  filter_upwards with j
  filter_upwards [t,M.run.family.denominatorStrict.tendsto_atTop.eventually
    (eventually_ge_atTop R)] with N z y
  let b := (j,N)
  have d : R ≤ M.meshCount b := y
  have v : R ≤ (M.nativeSide b).val := d.trans
    (Nat.le_mul_of_pos_left _ (M.run.family.period (M.data.periods j)).property)
  have l : 4 ∣ (M.nativeSide b).val := dvd_mul_of_dvd_left
    (M.data.trajectory.periodFour (M.data.periods j)) _
  obtain ⟨w,u⟩ := z (M.data.periods j)
  intro f e n x g
  exact (mul_le_mul_of_nonneg_left (h _ l v _ w f e.1 e.2 n x (d.trans g))
    (pow_nonneg (Nat.cast_nonneg _) k)).trans_lt (u (height x) (by exact_mod_cast g))

/-- Any bound on an energy reading by a polynomially amplified
single color transport plus an error needs the error to carry an
arbitrarily large fraction of the reading in the ordered limit. -/
theorem energy_vs_walk (i k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ b in latticeLimit, ∀ (f : M.ColorField b), M.SliceSource f →
      ∀ n x, M.meshCount b ≤ height x →
        (M.meshCount b : ℝ)^k * M.transportedNorm b f n x < ε * M.reading b i := by
  have s := M.level_pos i
  have r : Tendsto (fun b => M.reading b i) latticeLimit (𝓝 (M.level i)) := M.reading_limit i
  filter_upwards [r.eventually (lt_mem_nhds (half_lt_self s)),
    M.walk_small k (mul_pos p (half_pos s))] with b t w
  exact fun f e n x j => (w f e n x j).trans (mul_lt_mul_of_pos_left t p)

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.walk_small
#print axioms WilsonPublicCheck.MatchedModel.energy_vs_walk
