import math.BoundaryDimension
import math.Holography
import math.QuantumCenter

/-!
# Finite boundary codes at a geometric entropy scale

The least number of extra levels can be computed for every regulated
interval, and has the same leading exponent as the geodesic estimate.
Codes at different cutoffs may differ. No continuum duality or common
dynamics across cutoffs is assumed.
-/
namespace Theory.HolographicCode
noncomputable section
open Filter Topology Real Holography

def levels (s : ℝ) := ⌈exp s⌉₊

theorem rounding (s : ℝ) : 0 ≤ log (levels s) - s ∧
    log (levels s) - s ≤ (exp s)⁻¹ := by
  have h : exp s ≤ levels s := Nat.le_ceil _
  have p := (exp_pos s).trans_le h
  refine ⟨sub_nonneg.mpr ((le_log_iff_exp_le p).mpr h),?_⟩
  have e := log_le_sub_one_of_pos (div_pos p (exp_pos s))
  rw [log_div p.ne' (exp_pos _).ne',log_exp] at e
  refine e.trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (exp_pos s),add_mul,inv_mul_cancel₀ (exp_pos _).ne',
    one_mul,add_comm]
  exact (Nat.ceil_lt_add_one (exp_pos _).le).le

variable (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Nonempty X] [Nonempty Y] {L G ℓ ε : ℝ}

theorem interval_cost (hl : 0 < L) (hg : 0 < G) (he : 0 < ε) (hb : 2 * ε < ℓ) :
    IsLeast {d | Realizes X Y d (surfaceLength L ℓ ε / (4 * G))}
      (levels (surfaceLength L ℓ ε / (4 * G))) := by
  apply least_dimension
  rw [surfaceLength_eq L ℓ ε he hb]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by positivity) (log_nonneg ((one_le_div (by positivity : 0 < 2*ε)).mpr
    (hb.le.trans (le_add_of_nonneg_right (sqrt_nonneg _)))))

theorem interval_diverges (hl : 0 < L) (hg : 0 < G) (hb : 0 < ℓ) :
    Tendsto (fun ε => surfaceLength L ℓ ε / (4 * G)) (𝓝[>] 0) atTop := by
  have a : Tendsto (fun ε : ℝ => ℓ / ε) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hb
  have b : 0 < brownHenneaux L G / 3 := by unfold brownHenneaux; positivity
  have u := ((tendsto_log_atTop.comp a).const_mul_atTop b).atTop_add
    (interval_entropy_limit L G ℓ hg.ne' hb)
  exact u.congr fun ε => by simp [add_sub_cancel]

/-- In particular, a bounded-size auxiliary space cannot realize every
small cutoff, even if the entangled state can be freely retuned. -/
theorem unbounded (hl : 0 < L) (hg : 0 < G) (hb : 0 < ℓ) {d : ℝ → ℕ}
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), Realizes X Y (d ε) (surfaceLength L ℓ ε / (4 * G))) :
    Tendsto (fun ε => (d ε : ℝ)) (𝓝[>] (0:ℝ)) atTop :=
  tendsto_atTop_mono' _ (h.mono fun _ e => ((cost X Y).mp e).2)
    (tendsto_exp_atTop.comp (interval_diverges hl hg hb))

theorem level_log (hl : 0 < L) (hg : 0 < G) (hb : 0 < ℓ) :
    Tendsto (fun ε => log (levels (surfaceLength L ℓ ε / (4 * G))) -
      brownHenneaux L G / 3 * log (ℓ / ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (tendsto_exp_atTop.comp (interval_diverges hl hg hb)).inv_tendsto_atTop
  have b : Tendsto (fun ε => log (levels (surfaceLength L ℓ ε / (4 * G))) -
      surfaceLength L ℓ ε / (4 * G)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => (rounding _).1) (fun _ => (rounding _).2)
  simpa only [sub_add_sub_cancel,zero_add] using
    b.add (interval_entropy_limit L G ℓ hg.ne' hb)

/-- The ratio tends to one, including integer rounding. -/
theorem interval_scaling (hl : 0 < L) (hg : 0 < G) (hb : 0 < ℓ) :
    Tendsto (fun ε => (levels (surfaceLength L ℓ ε / (4 * G)) : ℝ) /
      (ℓ / ε) ^ (brownHenneaux L G / 3)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (level_log hl hg hb)
  simp only [Function.comp_def,exp_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have ep : 0 < ε := he
  have p (s : ℝ) : 0 < (levels s : ℝ) := (exp_pos s).trans_le (Nat.le_ceil _)
  rw [exp_sub,exp_log (p _),Real.rpow_def_of_pos (div_pos hb ep),mul_comm (log _)]

open KruskalRadius QuantumCenter

/-- A small nonzero correction needs a two-level edge system even
though it cannot support one perfectly readable unbiased bit. -/
theorem shrinking_cost {ι : Type*} {l : Filter ι} {z : ι → Plane} {R ℏ : ℝ}
    (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) (hd : ∀ᶠ i in l, z i ∈ region)
    (ht : Tendsto (fun i => (z i).1 * (z i).2) l (𝓝 1)) :
    ∀ᶠ i in l, IsLeast {d | Realizes X Y d (budget G ℏ (radius R (z i)))} 2 ∧
      budget G ℏ (radius R (z i)) < log 2 := by
  filter_upwards [hd,(vanishing G ℏ R hd ht).eventually (gt_mem_nhds
    (log_pos (by norm_num : (1:ℝ) < 2)))] with i hz hs
  have h : 0 < budget G ℏ (radius R (z i)) := by
    have hp : 0 < radius R (z i) := mul_pos hr (positive hz)
    rw [formula]
    positivity
  refine ⟨⟨(cost X Y).mpr ⟨h.le,?_⟩,?_⟩,hs⟩
  · norm_num
    exact (le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp hs.le
  intro d e
  have v := (one_lt_exp_iff.mpr h).trans_le ((cost X Y).mp e).2
  exact_mod_cast v

end
end Theory.HolographicCode
