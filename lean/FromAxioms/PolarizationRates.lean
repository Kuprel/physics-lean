import FromAxioms.FluxPump
import FromAxioms.UniversalWard

/-!
# Testing anomalies with intensities

Compare the intensities for the three representatives e, e+q and e−q
of one polarization. Their second difference eliminates the entire
unshifted amplitude, including any common coherent background. There
is no phase comparison between the three experimental settings.

Apply the test both to the heat-regulated current and to the level
crossings on the magnetic torus. The latter uses neither the existence
of compensating electric fluxes nor a curved probe.
-/
namespace FromAxioms.PolarizationRates
open Filter Topology HigherSpin Charges RegulatedWard ChiralRegulator
  AnomalyTraces ChiralMeasure
noncomputable section

variable {ι : Type} [Fintype ι]

def intensity (D : Geometry ι) (w : ι → ℂ) (r c : ℂ) :=
  ‖soft 1 w D.p D.q (D.e + c • D.q) + r‖^2

/-- The offset r need not have a limit, or even be bounded. -/
def contrast (D : Geometry ι) (w : ι → ℂ) (r : ℂ) :=
  intensity D w r 1 + intensity D w r (-1) - 2 * intensity D w r 0

theorem shifted (D : Geometry ι) (w : ι → ℂ) (c : ℂ) :
    soft 1 w D.p D.q (D.e + c • D.q) =
      soft 1 w D.p D.q D.e + c * ∑ i, w i := by
  unfold soft
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mink_add_smul,pow_one,pow_one]
  have hn := D.regular i
  field_simp

theorem difference (D : Geometry ι) (w : ι → ℂ) (r : ℂ) :
    contrast D w r = 2 * ‖∑ i, w i‖^2 := by
  simp only [contrast,intensity,shifted,one_mul,neg_one_mul,zero_mul,add_zero]
  let x := soft 1 w D.p D.q D.e
  let y := ∑ i, w i
  rw [show x + y + r = x + r + y by abel,
    show x + -y + r = x + r - y by abel,parallelogram_law_with_norm ℂ]
  ring

/-- Equality of both shifted intensities to the original in the limit
implies vanishing contrast. Neither intensity needs to converge. -/
theorem measured (f : ℕ → ℂ → ℝ)
    (hp : Tendsto (fun n => f n 1 - f n 0) atTop (𝓝 0))
    (hm : Tendsto (fun n => f n (-1) - f n 0) atTop (𝓝 0)) :
    Tendsto (fun n => f n 1 + f n (-1) - 2 * f n 0) atTop (𝓝 0) := by
  have h := hp.add hm
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by dsimp; ring)

/-- Only the total signed charge needs a limit. The number of channels,
their momenta and their relative phases may vary with the cutoff. -/
theorem zero_iff {C : ℕ → Type} [∀ n, Fintype (C n)] (D : ∀ n, Geometry (C n))
    (w : ∀ n, C n → ℂ) (r : ℕ → ℂ) {a : ℂ}
    (h : Tendsto (fun n => ∑ i, w n i) atTop (𝓝 a)) :
    Tendsto (fun n => contrast (D n) (w n) (r n)) atTop (𝓝 0) ↔ a = 0 := by
  simp only [difference]
  have lim := (h.norm.pow 2).const_mul (2:ℝ)
  exact ⟨fun hz => by simpa using tendsto_nhds_unique lim hz,
    fun he => by simpa [he] using lim⟩

section Heat
variable {l : List Kind} {g : Kind → ℝ} {τ : ℝ} (D : Geometry (Channels l))

def readout (l : List Kind) (g : Kind → ℝ) (τ : ℝ) (D : Geometry (Channels l))
    (B : Background) (d : Direction) (r : ℕ → ℂ) :=
  Tendsto (fun n => contrast D (fun i => (current τ B g d (l.get i) n : ℂ)) (r n))
    atTop (𝓝 0)

theorem test_iff (ht : 0 < τ) (B : Background) (d : Direction) (r : ℕ → ℂ) :
    readout l g τ D B d r ↔ Test l g B τ D d := by
  let w := fun n (i : Channels l) => (current τ B g d (l.get i) n : ℂ)
  let v := fun i : Channels l => (limitCharge B g d (l.get i) : ℂ)
  have lim (i : Channels l) : Tendsto (fun n => w n i) atTop (𝓝 (v i)) :=
    (current_limit ht B g d (l.get i)).ofReal
  have hs : Tendsto (fun n => ∑ i, w n i) atTop (𝓝 (∑ i, v i)) :=
    tendsto_finsetSum _ fun i _ => lim i
  refine (zero_iff (C := fun _ => Channels l) (fun _ => D) w r hs).trans ?_
  change (∑ i, v i) = 0 ↔ Stable D (fun N e => soft 1 (w N) D.p D.q e)
  simpa only [add_zero] using
    (conservation D w v lim (fun _ _ => 0) (fun _ => by simp)).symm

/-- In the general multiplet calculation four intensity differences,
each for three polarization settings, are necessary and sufficient. -/
theorem gauge_anomaly_cancellation (G : Gravity l g) (ht : 0 < τ) (hl : Allowed l)
    (B C : Background) (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    (r₁ r₂ r₃ r₄ : ℕ → ℂ) :
    (readout l g τ D B UniversalWard.hyper r₁ ∧
     readout l g τ D B UniversalWard.colour r₂ ∧
     readout l g τ D B UniversalWard.weak r₃ ∧
     readout l g τ D C UniversalWard.hyper r₄) ↔ Consistent l := by
  simp only [test_iff D ht]
  exact UniversalWard.four_iff G D B C ht hl hi

end Heat

section Flat

/-- In the flat experiment each cell contributes the local crossing
charge per squared area to a spin-one soft factor. -/
structure ArrayProbe where
  size : ℕ → ℕ
  profile : ∀ n, FluxPump.Profile (Fin (size n + 1))
  detector : ∀ n, Geometry (Fin (size n + 1))
  offset : ℕ → ℂ

variable (A : ArrayProbe)

def charge (l : List Kind) (u : ℝ) (n : ℕ) (i : Fin (A.size n+1)) : ℂ :=
  ((FluxPump.matter (A.profile n) l n 0 u i / area n ^ 2 : ℝ) : ℂ)

def flat (l : List Kind) (u : ℝ) :=
  Tendsto (fun n => contrast (A.detector n) (charge A l u n) (A.offset n)) atTop (𝓝 0)

theorem limit (l : List Kind) (u : ℝ) :
    Tendsto (fun n => ∑ i, charge A l u n i) atTop (𝓝 (anomaly l 0 0 u 1 0 : ℂ)) := by
  simp only [charge,← Complex.ofReal_sum,← Finset.sum_div,FluxPump.net]
  apply Tendsto.ofReal
  have hk (k : Kind) :
      Tendsto (fun n => AnomalyTraces.weights k (density MeasureWard.flat n) 0 0 u 1) atTop
        (𝓝 (AnomalyTraces.weights k (fun q => q^3 + 0*q) 0 0 u 1)) := by
    have ht (q : ℝ) := density_limit MeasureWard.flat q
    simp only [MeasureWard.flat,ChiralRegulator.index,Nat.cast_zero,sub_zero] at ht
    unfold AnomalyTraces.weights
    split_ifs <;> repeat' first | apply Tendsto.const_mul | apply Tendsto.add | exact ht _
  unfold anomaly
  induction l with
  | nil => exact tendsto_const_nhds
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hk k).add ih

theorem flat_iff (l : List Kind) (u : ℝ) :
    flat A l u ↔ anomaly l 0 0 u 1 0 = 0 :=
  (zero_iff (C := fun n => Fin (A.size n+1)) A.detector (charge A l u) A.offset
    (limit A l u)).trans Complex.ofReal_eq_zero

open ChargeTests

theorem isolate {m : ℕ} (hm : 0 < m) {q r u : ℝ}
    (h : flat A (copies m (family q r)) u) :
    6*u^2 * weakSum (family q r) + cubicSum (family q r) = 0 := by
  have hh := (flat_iff A _ _).mp h
  unfold anomaly copies at hh
  rw [List.map_flatten,List.map_replicate,List.sum_flatten,List.map_replicate,
    List.sum_replicate,nsmul_eq_mul] at hh
  have he : anomaly (family q r) 0 0 u 1 0 = 0 :=
    (mul_eq_zero.mp hh).resolve_left (by positivity)
  simpa using FluxPump.separate (allowed q r) 0 u he

variable (B : ArrayProbe)

/-- Both arrays may change with the cutoff, and need not be related.
No electric Gauss law is imposed on either array. -/
theorem family_iff {m : ℕ} (hm : 0 < m) (q r : ℝ) :
    (flat A (copies m (family q r)) 0 ∧ flat B (copies m (family q r)) 1) ↔
      Consistent (family q r) := by
  constructor
  · rintro ⟨h₀,h₁⟩
    have hc : cubicSum (family q r) = 0 := by simpa using isolate A hm h₀
    have hw : weakSum (family q r) = 0 := by linarith [isolate B hm h₁]
    refine ⟨strongSum_family q r,hw,?_,hc⟩
    rw [gravitySum_family]
    rw [weakSum_family] at hw
    rw [cubicSum_family,hw] at hc
    exact (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp (by linarith)
  · intro h
    obtain ⟨h₀,h₁⟩ := (FluxPump.family_iff hm q r).mpr ((charges_forced q r).mp h)
    exact ⟨(flat_iff A _ _).mpr (FluxPump.necessary h₀),
      (flat_iff B _ _).mpr (FluxPump.necessary h₁)⟩

/-- Agreement of the measured intensities in the two shifted settings
with the original intensity as the cutoff is removed. -/
def unchanged (l : List Kind) (u : ℝ) :=
  let f := fun n => intensity (A.detector n) (charge A l u n) (A.offset n)
  ∀ c : ℂ, c = 1 ∨ c = -1 → Tendsto (fun n => f n c - f n 0) atTop (𝓝 0)

theorem charges {m : ℕ} (hm : 0 < m) {q r : ℝ}
    (h₀ : unchanged A (copies m (family q r)) 0)
    (h₁ : unchanged B (copies m (family q r)) 1) :
    Consistent (family q r) ∧ q = 2/3 ∧ r = -1 := by
  have aux (P : ArrayProbe) (u : ℝ) (h : unchanged P (copies m (family q r)) u) :
      flat P (copies m (family q r)) u :=
    measured (fun n => intensity (P.detector n) (charge P (copies m (family q r)) u n)
      (P.offset n)) (h _ (Or.inl rfl)) (h _ (Or.inr rfl))
  have hc := (family_iff A B hm q r).mp ⟨aux A 0 h₀,aux B 1 h₁⟩
  exact ⟨hc,(charges_forced q r).mp hc⟩

end Flat
end
end FromAxioms.PolarizationRates
