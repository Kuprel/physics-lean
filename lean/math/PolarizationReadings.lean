import math.FamilyReadings
import math.ChiralExperiments

/-!
# A two-frame test of the net crossing current

The ordinary array is read at its reference setting. A separate pickup
sums the normalized crossing charges into one line at rest. Compare one
binary event on this pickup in two frames. The two shifted intensities
of the original array are conclusions, with no prescribed charges,
trajectories of its individual cells or rate of convergence.
-/

namespace Theory
noncomputable section
open Filter Topology Charges ChargeTests PolarizationRates ProbeIntensities
  TransitionMeter RayEmission Gauge StaticExperiments

namespace PolarizationReadings

/-- The pickup is a single time-directed line. Its background is added
separately, so it may vary with the run and the observing frame. -/
def pickup : Beam Unit where
  p := fun _ => ![1,0,0,0]
  real := by intro; rw [qC, HigherSpin.mink_vec]; norm_num
  away := by intro; rw [qC, HigherSpin.mink_vec]; norm_num
  background := fun _ _ => 0
  regular := fun _ => continuousAt_const

def pulse (w : ℂ) (ω a : ℝ) (r : ℂ) : ℂ :=
  signal pickup (fun _ => w) (shiftFrame a 0) ω + Complex.I * ω * r

def protocol (w : ℂ) (ω : ℝ) (r : Bool → ℂ) (b : Bool) (_ _ : Unit) : ℝ :=
  click (pulse w ω (if b then 1 else 0) (r b))

def net (A : ArrayProbe) (l : List Kind) (u : ℝ) (n : ℕ) : ℂ :=
  ∑ i, charge A l u n i

/-- Only one nontrivial frame is used. It fixes the momentum of the
ray and is continuously connected to the reference frame. -/
theorem frames : shiftFrame 0 0 = 1 ∧ observer (shiftFrame 1 0) :=
  ⟨shiftFrame_zero, RayEmission.allowed 1 0⟩

theorem pulse_linear (w : ℂ) (ω a : ℝ) (r : ℂ) :
    pulse w ω a r =
      w * signal pickup (fun _ => 1) (shiftFrame a 0) ω + Complex.I * ω * r := by
  simp [pulse, signal, pickup, line]
  ring

/-- Compute the residue from the Fourier integral for a single rest
trajectory. Its reference value is zero and its shifted value is one. -/
theorem response (a : ℝ) :
    Tendsto (signal pickup (fun _ => 1) (shiftFrame a 0)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  have h := RayEmission.factor pickup (fun _ => 1) a 0
  have v : HigherSpin.soft 1 (fun _ : Unit => 1) pickup.p qC pol = 0 := by
    simp [HigherSpin.soft, pickup, qC, pol, HigherSpin.mink_vec]
  let D : RegulatedWard.Geometry Unit := ⟨pickup.p, qC, pol, pickup.away⟩
  have sh : HigherSpin.soft 1 (fun _ : Unit => 1) pickup.p qC (pol + (a : ℂ) • qC) =
      HigherSpin.soft 1 (fun _ : Unit => 1) pickup.p qC pol + (a : ℂ) * ∑ _ : Unit, (1 : ℂ) :=
    PolarizationRates.shifted D (fun _ => 1) (a : ℂ)
  simpa only [Complex.ofReal_zero, zero_mul, add_zero, sh, v, zero_add,
    Fintype.sum_unique, mul_one] using h

/-- Frequency and array size may vary together. The only restriction
on the nuisance signal is a bound along the selected runs. -/
theorem pulse_limit {w r : ℕ → ℂ} {ω : ℕ → ℝ} {z : ℂ} {C : ℝ}
    (hw : Tendsto w atTop (𝓝 z)) (hω : Tendsto ω atTop (𝓝[>] 0))
    (hr : ∀ k, ‖r k‖ ≤ C) (a : ℝ) :
    Tendsto (fun k => pulse (w k) (ω k) a (r k)) atTop (𝓝 (z * a)) := by
  have freq : Tendsto (fun k => (ω k : ℂ)) atTop (𝓝 0) := by
    simpa using (hω.mono_right nhdsWithin_le_nhds).ofReal
  have noise : Tendsto (fun k => Complex.I * (ω k : ℂ) * r k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => ‖(ω k : ℂ)‖ * C) ?_ ?_
    · intro k
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left (hr k) (norm_nonneg _)
    · simpa using freq.norm.mul_const C
  simpa only [pulse_linear, Function.comp_apply, add_zero] using
    (hw.mul ((response a).comp hω)).add noise

/-- A fixed gap below saturation for the ordinary unshifted reading. -/
def Headroom (A : ArrayProbe) (l : List Kind) (u : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n, click (baseline A l u n) ≤ 1 - δ

theorem headroom_iff (A : ArrayProbe) (l : List Kind) (u : ℝ) :
    Headroom A l u ↔ Bounded A l u := by
  have ref (n : ℕ) :
      intensity (A.detector n) (charge A l u n) (A.offset n) 0 = ‖baseline A l u n‖^2 := by
    rw [shift, zero_mul, add_zero]
  constructor
  · rintro ⟨δ,hδ,h⟩
    refine ⟨1 / δ, fun n => ?_⟩
    rw [ref, le_div_iff₀ hδ]
    have hn := h n
    rw [click, div_le_iff₀ (by positivity)] at hn
    nlinarith
  · rintro ⟨C,h⟩
    have hc : 0 ≤ C := by
      have h0 := h 0
      rw [ref] at h0
      exact le_trans (sq_nonneg _) h0
    refine ⟨1 / (1+C), by positivity, fun n => ?_⟩
    have hn := h n
    rw [ref] at hn
    rw [click, show 1 - 1 / (1+C) = C / (1+C) by
      field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Normalization makes the total independent of the cell profiles. -/
theorem net_eq (A : ArrayProbe) (l : List Kind) (u : ℝ) (n : ℕ) :
    net A l u n = (((l.map fun k => AnomalyTraces.weights k
      (ChiralMeasure.density MeasureWard.flat n) 0 0 u 1).sum : ℝ) : ℂ) := by
  simp only [net, charge, ← Complex.ofReal_sum, ← Finset.sum_div, FluxPump.net]

section Calibration
open ChiralMeasure (area band)
open FluxPump (population transfer)

/-- The opposite chiral kernel has dimension zero when the band is
positive. Thus transfer for one charge has the same sign in every
cell, even when profiles differ between levels. -/
theorem transfer_abs {C : Type} [Fintype C] (P : FluxPump.Profile C) (n : ℕ) (q : ℝ) :
    ∑ x, |transfer P n q x| = |q| * (band n q : ℝ)^2 := by
  have ha : 0 < area n := by unfold area; positivity
  have hz (x : C) : population P n q (-(band n q : ℤ)) x = 0 := by
    by_cases h : band n q = 0
    · simp [population, FluxPump.levels, h]
    · rw [population, FluxPump.rank, TorusIndex.opposite ha (Nat.pos_of_ne_zero h)]
      simp
  have hp (x : C) : 0 ≤ population P n q (band n q) x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => P.positive _ _ i j x
  by_cases hq : q < 0
  · have neg (x : C) : transfer P n q x ≤ 0 := by
      simp only [transfer, FluxPump.flux, hq, ite_true, neg_neg, hz]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (hp x))
    simp_rw [abs_of_nonpos (neg _)]
    rw [Finset.sum_neg_distrib, FluxPump.total, abs_of_neg hq, neg_mul]
  · have pos (x : C) : 0 ≤ transfer P n q x := by
      simp only [transfer, FluxPump.flux, hq, ite_false, hz, mul_one, sub_zero]
      exact mul_nonneg (le_of_not_gt hq) (hp x)
    simp_rw [abs_of_nonneg (pos _)]
    rw [FluxPump.total, abs_of_nonneg (le_of_not_gt hq)]

variable (A : ArrayProbe)

/-- A uniform bound on the sum of absolute transfers per squared area. -/
def Controlled (f : ∀ n, Fin (A.size n + 1) → ℝ) : Prop :=
  ∃ C : ℝ, ∀ n, (∑ i, |f n i|) ≤ C * area n ^ 2

variable {A} {f g : ∀ n, Fin (A.size n + 1) → ℝ}

theorem Controlled.add (hf : Controlled A f) (hg : Controlled A g) :
    Controlled A (fun n i => f n i + g n i) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨c+d, fun n => ?_⟩
  rw [add_mul]
  exact (Finset.sum_le_sum (fun i _ => abs_add_le (f n i) (g n i))).trans
    ((Finset.sum_add_distrib).le.trans (add_le_add (hc n) (hd n)))

theorem Controlled.mul (c : ℝ) (hf : Controlled A f) :
    Controlled A (fun n i => c * f n i) := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨|c| * d, fun n => ?_⟩
  simp only [abs_mul, ← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd n) (abs_nonneg c)

variable (A)

theorem controlled_transfer (q : ℝ) :
    Controlled A (fun n i => transfer (A.profile n) n q i) := by
  refine ⟨|q|^3, fun n => ?_⟩
  rw [transfer_abs]
  have le : (band n q : ℝ) ≤ area n * |q| :=
    Nat.floor_le (by unfold area; positivity)
  calc
    _ ≤ |q| * (area n * |q|)^2 := by gcongr
    _ = _ := by ring

theorem controlled_matter (l : List Kind) (u : ℝ) :
    Controlled A (fun n i => FluxPump.matter (A.profile n) l n 0 u i) := by
  induction l with
  | nil => exact ⟨0, by simp [FluxPump.matter]⟩
  | cons k l ih =>
    simp only [FluxPump.matter, List.map_cons, List.sum_cons] at *
    apply Controlled.add _ ih
    simp only [AnomalyTraces.weights, one_mul, add_zero, sub_zero]
    apply Controlled.mul
    by_cases hc : k.colours = 3 <;> by_cases hw : k.partners = 2 <;>
      simp only [hc, hw, ite_true, ite_false] <;>
      repeat' first | apply Controlled.add | apply controlled_transfer

theorem charge_norm (l : List Kind) (u : ℝ) :
    ∃ C : ℝ, ∀ n, (∑ i, ‖charge A l u n i‖) ≤ C := by
  obtain ⟨C,hC⟩ := controlled_matter A l u
  refine ⟨C, fun n => ?_⟩
  have ha : 0 < area n := by unfold area; positivity
  simp only [charge, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ha),
    ← Finset.sum_div]
  exact (div_le_iff₀ (by positivity)).mpr (hC n)

/-- The detector geometry enters only through its transverse response.
One finite set of fixed trajectories automatically supplies a bound. -/
def Calibrated : Prop :=
  ∃ G R : ℝ, 0 ≤ G ∧
    (∀ n i, ‖HigherSpin.mink ((A.detector n).p i) (A.detector n).e /
      HigherSpin.mink ((A.detector n).p i) (A.detector n).q‖ ≤ G) ∧
    ∀ n, ‖A.offset n‖ ≤ R

/-- For probes with bounded geometric gain and common offset, profile
normalization supplies the reference bound independently of size. -/
theorem calibrated {A : ArrayProbe} (h : Calibrated A) (l : List Kind) (u : ℝ) :
    Headroom A l u := by
  obtain ⟨G,R,hg,gain,offset⟩ := h
  obtain ⟨C,hC⟩ := charge_norm A l u
  apply (headroom_iff _ _ _).mpr
  refine ⟨(C * G + R)^2, fun n => ?_⟩
  rw [shift, zero_mul, add_zero]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_add_le _ _).trans (add_le_add ?_ (offset n))
  simp only [HigherSpin.soft, pow_one, mul_div_assoc]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖charge A l u n i‖ * G := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (gain n i) (norm_nonneg _)
    _ ≤ C * G := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hC n) hg

/-- A fixed geometry on a finite set of channels can be reused on
arbitrarily large arrays. No bound on the number of cells is needed. -/
theorem fixed_geometry {ι : Type} [Fintype ι] (D : RegulatedWard.Geometry ι)
    (tag : ∀ n, Fin (A.size n + 1) → ι) (r : ℂ)
    (hp : ∀ n i, (A.detector n).p i = D.p (tag n i))
    (hq : ∀ n, (A.detector n).q = D.q)
    (he : ∀ n, (A.detector n).e = D.e)
    (hr : ∀ n, A.offset n = r) : Calibrated A := by
  let g := fun j => ‖HigherSpin.mink (D.p j) D.e / HigherSpin.mink (D.p j) D.q‖
  refine ⟨∑ j, g j, ‖r‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_, by simp [hr]⟩
  intro n i
  rw [hp, hq, he]
  exact Finset.single_le_sum (f := g) (fun _ _ => norm_nonneg _) (Finset.mem_univ (tag n i))

/-- With fixed equipment, an independent pair of neutral samples
also suffices. No reference-intensity bound is assumed separately. -/
theorem of_samples {P S : Type*} (T : StaticTest P S) {q e : ℝ}
    {Z N Z' N' m : ℕ} (independent : Z * N' ≠ Z' * N)
    (sample : ChiralExperiments.samples T q e Z N Z' N') (hm : 0 < m)
    (A B : ArrayProbe) (ga : Calibrated A) (gb : Calibrated B) :
    unchanged A (copies m (family q e)) 0 ∧ unchanged B (copies m (family q e)) 1 :=
  ChiralExperiments.intensities T independent sample hm A B
    ((headroom_iff _ _ _).mp (calibrated ga _ _))
    ((headroom_iff _ _ _).mp (calibrated gb _ _))
end Calibration

/-- A one-cell detector with fixed geometry and a specified common
offset. Its rest trajectory has zero transverse contraction. -/
def oneCell (offset : ℕ → ℂ) : ArrayProbe where
  size := fun _ => 0
  profile := fun _ => ⟨fun _ _ _ _ _ => 1, by intros; exact zero_le_one, by simp⟩
  detector := fun _ => ⟨fun _ => ![1,0,0,0], qC, pol,
    by intro; rw [qC, HigherSpin.mink_vec]; norm_num⟩
  offset := offset

theorem reference (offset : ℕ → ℂ) (l : List Kind) (u : ℝ) (n : ℕ) :
    baseline (oneCell offset) l u n = offset n := by
  simp [baseline, oneCell, HigherSpin.soft, HigherSpin.mink_vec, pol, qC]

open ChiralMeasure (area band)

/-- On areas 6k+3 the fractional bands round differently. Even for
the usual charges the finite net is nonzero, of order 1/area. -/
theorem residual (A : ArrayProbe) (k : ℕ) :
    net A (family (2/3) (-1)) 0 (6*k+2) =
      (((3 * area (6*k+2))⁻¹ : ℝ) : ℂ) := by
  have calcBand (q : ℝ) (m : ℕ) (lo : m ≤ area (6*k+2) * |q|)
      (hi : area (6*k+2) * |q| < m + 1) : band (6*k+2) q = m :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans lo)).mpr ⟨lo, hi⟩
  have a := calcBand (1/6) k (by norm_num [area]; linarith) (by norm_num [area]; linarith)
  have b := calcBand (2/3) (4*k+2) (by norm_num [area]; linarith) (by norm_num [area]; linarith)
  have c := calcBand (-(1/3)) (2*k+1) (by norm_num [area]; linarith) (by norm_num [area]; linarith)
  have d := calcBand (-(1/2)) (3*k+1) (by norm_num [area]; linarith) (by norm_num [area]; linarith)
  have e := calcBand (-1) (6*k+3) (by norm_num [area]; linarith) (by norm_num [area])
  rw [net_eq, Complex.ofReal_inj]
  norm_num [family, AnomalyTraces.weights, down, neutrino]
  norm_num [ChiralMeasure.density, a, b, c, d, e, MeasureWard.flat, ChiralRegulator.index]
  unfold area
  push_cast
  field_simp
  ring

def growing := oneCell fun n => ((3 * area n : ℝ) : ℂ)
end PolarizationReadings
end
end Theory
