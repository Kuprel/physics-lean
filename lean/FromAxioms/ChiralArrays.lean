import FromAxioms.TorusReadings

/-!
# When two flat polarization probes give exact electric fluxes

The measured intensity limit fixes a cubic sum. If the hypercharges
share a denominator, the array area can be chosen to remove every
rounding error simultaneously, at arbitrarily large sizes. This
constructs the compensating fluxes even for prescribed cell profiles.
A colour-sensitive experiment can still detect an anomaly.
-/
namespace FromAxioms.ChiralArrays
noncomputable section
open Filter Charges ChiralMeasure AnomalyTraces PolarizationRates

def integral (m : ℕ) (q : ℝ) : Prop := ∃ z : ℤ, area m * q = z

def commensurate (l : List Kind) : Prop := ∃ m, ∀ k ∈ l, integral m k.Y

def size (m r : ℕ) := m * (r+1) + r

theorem product (m r : ℕ) : area (size m r) = area m * area r := by
  unfold size area
  push_cast
  ring

theorem extend {m : ℕ} {q : ℝ} (h : integral m q) (r : ℕ) : integral (size m r) q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z * ((r:ℤ)+1),?_⟩
  rw [product,mul_right_comm,hz]
  unfold area
  push_cast
  rfl

/-- Only individual rational charges are needed, with no fixed
denominator or restriction on the ordering of the multiplets. -/
theorem common (l : List Kind) (h : ∀ k ∈ l, ∃ m, integral m k.Y) : commensurate l := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons k l ih =>
    obtain ⟨m,hm⟩ := h k (by simp)
    obtain ⟨r,hr⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨size m r,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact extend hm r
    · rw [show size m r = size r m by unfold size; ring]
      exact extend (hr i hi) m

theorem shifted {m : ℕ} {q u : ℝ} (h : integral m q) (hu : u = 0 ∨ u = 1) :
    integral m (q+u) ∧ integral m (q-u) := by
  rcases hu with rfl|rfl
  · simpa using And.intro h h
  obtain ⟨z,hz⟩ := h
  refine ⟨⟨z + ((m:ℤ)+1),?_⟩,⟨z - ((m:ℤ)+1),?_⟩⟩
  · rw [mul_add,hz,mul_one]
    unfold area
    push_cast
    rfl
  · rw [mul_sub,hz,mul_one]
    unfold area
    push_cast
    rfl

theorem no_rounding {m : ℕ} {q : ℝ} (h : integral m q) :
    density MeasureWard.flat m q = q^3 := by
  obtain ⟨z,hz⟩ := h
  have ha : 0 < area m := by unfold area; positivity
  have hm : area m * |q| = (z.natAbs : ℝ) := by
    rw [← abs_of_pos ha,← abs_mul,hz]
    cases z with
    | ofNat n => simp
    | negSucc n => simp [Int.negSucc_eq]
  have he : (band m q : ℝ) = area m * |q| := by rw [band,hm,Nat.floor_natCast]
  rw [density,he,mul_div_cancel_left₀ _ ha.ne',sq_abs]
  simp only [MeasureWard.flat,ChiralRegulator.index]
  push_cast
  ring

theorem exact_sum {l : List Kind} {m : ℕ} {u : ℝ}
    (h : ∀ k ∈ l, integral m k.Y) (hu : u = 0 ∨ u = 1) :
    (l.map fun k => weights k (density MeasureWard.flat m) 0 0 u 1).sum =
      anomaly l 0 0 u 1 0 := by
  unfold anomaly
  congr 1
  apply List.map_congr_left
  intro k hk
  have hy := h k hk
  obtain ⟨hp,hm⟩ := shifted hy hu
  simp only [weights,one_mul,zero_mul,add_zero,sub_zero,no_rounding hy,no_rounding hp,
    no_rounding hm]

variable {l : List Kind} {u : ℝ}

/-- At each multiple of the common denominator route the measured charge through one
cell of any nonempty finite array. The normalized profiles are arbitrary. -/
theorem profiles (h : commensurate l) (hu : u = 0 ∨ u = 1)
    (zero : anomaly l 0 0 u 1 0 = 0) (r : ℕ) :
    ∃ n ≥ r, ∀ (C : Type) [Fintype C] (P : FluxPump.Profile C) (_ : C),
      ∃ E : C → C → ℝ, ∀ x, FluxPump.divergence E x = FluxPump.matter P l n 0 u x := by
  obtain ⟨m,hm⟩ := h
  refine ⟨size m r,Nat.le_add_left _ _,?_⟩
  intro C _ P o
  exact FluxPump.route P o l _ _ _ ((exact_sum (fun k hk => extend (hm k hk) r) hu).trans zero)

theorem flux_iff (h : commensurate l) (hu : u = 0 ∨ u = 1) :
    FluxPump.admits l 0 u ↔ anomaly l 0 0 u 1 0 = 0 := by
  refine ⟨FluxPump.necessary,fun zero => frequently_atTop.mpr ?_⟩
  intro r
  obtain ⟨n,hn,route⟩ := profiles h hu zero r
  let P : FluxPump.Profile (Fin 1) := ⟨fun _ _ _ _ _ => 1,by intros; exact zero_le_one,by simp⟩
  exact ⟨n,hn,0,P,route _ P 0⟩

theorem flux_of_intensity {A : ArrayProbe} (h : commensurate l) (hu : u = 0 ∨ u = 1)
    (lab : unchanged A l u) : FluxPump.admits l 0 u :=
  (flux_iff h hu).mpr ((flat_iff A l u).mp
    (measured (fun n => intensity (A.detector n) (charge A l u n) (A.offset n))
      (lab _ (Or.inl rfl)) (lab _ (Or.inr rfl))))

theorem both {A B : ArrayProbe} (h : ∀ k ∈ l, ∃ m, integral m k.Y)
    (left : unchanged A l 0) (right : unchanged B l 1) :
    FluxPump.admits l 0 0 ∧ FluxPump.admits l 0 1 :=
  ⟨flux_of_intensity (common l h) (Or.inl rfl) left,
    flux_of_intensity (common l h) (Or.inr rfl) right⟩

/-- A triplet and three opposite singlets all have the same unit
hypercharge. Neither flat probe distinguishes the colour multiplicity. -/
def exampleList : List Kind :=
  [⟨3,1,1,1⟩,⟨1,1,-1,1⟩,⟨1,1,-1,1⟩,⟨1,1,-1,1⟩]

theorem colour_obstruction (R : Regulator) (B C : ChiralRegulator.Background) :
    Allowed exampleList ∧ FluxPump.admits exampleList 0 0 ∧
    FluxPump.admits exampleList 0 1 ∧ ¬ consistent R B C exampleList := by
  have h : commensurate exampleList := by
    refine ⟨0,fun k hk => ⟨1,?_⟩⟩
    simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> norm_num [area]
  refine ⟨by norm_num [Allowed,exampleList],(flux_iff h (Or.inl rfl)).mpr ?_,
    (flux_iff h (Or.inr rfl)).mpr ?_,?_⟩
  · norm_num [anomaly,exampleList,weights]
  · norm_num [anomaly,exampleList,weights]
  · intro gauge
    have e := (invariant_iff R B exampleList 1 0 0 1).mp (gauge 1 0 0 1).1
    norm_num [anomaly,exampleList,weights] at e
    linarith

/-- On unrestricted real charges the limiting test alone loses
information. These two irrational charges have cubes summing to
fourteen, but their rounded level counts differ at every size. -/
def irrationalList : List Kind :=
  [⟨1,1,1,1+Real.sqrt 2⟩,⟨1,1,1,1-Real.sqrt 2⟩] ++ List.replicate 14 ⟨1,1,-1,1⟩

theorem sum_formula (f : ℝ → ℝ) (u : ℝ) :
    (irrationalList.map fun k => weights k f 0 0 u 1).sum =
      f (1+Real.sqrt 2) + f (1-Real.sqrt 2) - 14 * f 1 := by
  simp only [irrationalList,List.map_append,List.sum_append,List.map_replicate,
    List.sum_replicate,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  norm_num [weights, nsmul_eq_mul]
  ring

theorem limiting (A : ArrayProbe) (u : ℝ) : flat A irrationalList u := by
  apply (flat_iff A irrationalList u).mpr
  unfold anomaly
  rw [sum_formula]
  have e : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 6 * e

theorem count_gap (n : ℕ) :
    (band n (1-Real.sqrt 2) : ℝ) < band n (1+Real.sqrt 2) := by
  have e : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have a : 1 ≤ area n := by unfold area; simp
  have h := Nat.lt_floor_add_one (area n * |1+Real.sqrt 2|)
  have k := Nat.floor_le (show 0 ≤ area n * |1-Real.sqrt 2| from
    mul_nonneg (zero_le_one.trans a) (abs_nonneg _))
  change area n * |1+Real.sqrt 2| < (band n (1+Real.sqrt 2) : ℝ) + 1 at h
  change (band n (1-Real.sqrt 2) : ℝ) ≤ area n * |1-Real.sqrt 2| at k
  rw [abs_of_pos (by linarith : 0 < 1+Real.sqrt 2)] at h
  rw [abs_of_neg (by linarith : 1-Real.sqrt 2 < 0)] at k
  linarith

theorem no_exact_flux (u : ℝ) : ¬ FluxPump.admits irrationalList 0 u := by
  intro test
  obtain ⟨n,_,m,P,E,he⟩ := frequently_atTop.mp test 0
  have s := FluxPump.net P irrationalList n 0 u
  rw [← funext he,FluxPump.closed,zero_div,sum_formula] at s
  have hp : area n ≠ 0 := by unfold area; positivity
  rw [no_rounding (m := n) (q := 1) ⟨(n:ℤ)+1,by simp [area]⟩] at s
  simp only [density,MeasureWard.flat,ChiralRegulator.index,Nat.cast_zero,sub_zero,add_zero,
    one_pow] at s
  let x := band n (1+Real.sqrt 2)
  let y := band n (1-Real.sqrt 2)
  have lt : (y:ℝ) < x := count_gap n
  have gap : (x:ℝ)^2 - (y:ℝ)^2 ≠ 0 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) y]
  apply irrational_sqrt_two.ne_rational
    (14 * ((n:ℤ)+1)^2 - (x:ℤ)^2 - (y:ℤ)^2) ((x:ℤ)^2 - (y:ℤ)^2)
  push_cast
  apply (eq_div_iff gap).mpr
  field_simp at s
  unfold x y
  unfold area at s
  linarith

theorem rounding_obstruction (A B : ArrayProbe) :
    Allowed irrationalList ∧ flat A irrationalList 0 ∧ flat B irrationalList 1 ∧
    ¬ FluxPump.admits irrationalList 0 0 ∧ ¬ FluxPump.admits irrationalList 0 1 := by
  refine ⟨?_,limiting _ _,limiting _ _,no_exact_flux _,no_exact_flux _⟩
  intro k hk
  simp only [irrationalList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_replicate] at hk
  rcases hk with (rfl|rfl)|⟨_,rfl⟩ <;> norm_num

open Topology SourceNode PolarizationReadings TorusReadings

/-- The two A19 arrays suffice for any finite list of individually
rational hypercharges. No minimal-family scan is used. -/
theorem chiral_flux_balance {A B : ArrayProbe}
    (h : ∀ k ∈ l, ∃ m, integral m k.Y) (test : A19.polarization A B l) :
    FluxPump.admits l 0 0 ∧ FluxPump.admits l 0 1 := by
  obtain ⟨left,right⟩ := TorusReadings.polarization_intensities test
  exact both h left right

/-- A single cell with a rest current and a transverse polarization.
The unshifted signal is zero, independently of its charge. -/
def rest : ArrayProbe where
  size _ := 0
  profile _ := ⟨fun _ _ _ _ _ => 1,by intros; exact zero_le_one,by simp⟩
  detector _ := ⟨fun _ => ![1,0,0,0],![1,0,0,1],![0,1,0,0],
    by intro; rw [HigherSpin.mink_vec]; norm_num⟩
  offset _ := 0

theorem nonsaturation (l : List Kind) (u : ℝ) : Headroom rest l u := by
  refine ⟨1,zero_lt_one,fun n => ?_⟩
  simp [TransitionMeter.click,ProbeIntensities.baseline,rest,HigherSpin.soft,HigherSpin.mink]

/-- A19 allows the bounded background to vary with the request and
the frame. Fix a positive frequency first. If the net charge tends
to zero, then at sufficiently large sizes the backgrounds needed
to cancel the two pickup signals both have norm at most one. -/
theorem trials_of_flat {A : ArrayProbe} (h : flat A l u) : trials A l u := by
  have lim : Tendsto (net A l u) atTop (𝓝 0) := by
    have t := PolarizationRates.limit A l u
    rw [(flat_iff A l u).mp h,Complex.ofReal_zero] at t
    exact t
  refine ⟨1,fun N ε hε => ?_⟩
  let ω := ε / 2
  have hp : 0 < ω := half_pos hε
  let F (b : Bool) := RayEmission.signal pickup (fun _ => 1)
    (Gauge.shiftFrame (if b then 1 else 0) 0) ω
  let d := Complex.I * (ω : ℂ)
  have hd : d ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
  let r (n : ℕ) (b : Bool) := -(net A l u n * F b) / d
  have small (b : Bool) : ∀ᶠ n in atTop, ‖r n b‖ < 1 := by
    have t : Tendsto (fun n => r n b) atTop (𝓝 0) := by
      simpa only [zero_mul,neg_zero,zero_div] using ((lim.mul_const (F b)).neg.div_const d)
    exact t.norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨n,hn,ht,hf⟩ := ((eventually_ge_atTop N).and ((small true).and (small false))).exists
  refine ⟨n,ω,r n,hn,hp,half_lt_self hε,?_,?_⟩
  · intro b
    cases b
    · exact hf.le
    · exact ht.le
  · have zero (b : Bool) : pulse (net A l u n) ω (if b then 1 else 0) (r n b) = 0 := by
      rw [pulse_linear]
      change net A l u n * F b + d * (-(net A l u n * F b) / d) = 0
      rw [mul_div_cancel₀ _ hd,add_neg_cancel]
    intro b c _ _
    simp only [protocol,zero]

theorem flat_test (a : anomaly l 0 0 0 1 0 = 0) (b : anomaly l 0 0 1 1 0 = 0) :
    A19.polarization rest rest l :=
  ⟨trials_of_flat ((flat_iff rest l 0).mpr a),trials_of_flat ((flat_iff rest l 1).mpr b),
   nonsaturation _ _,nonsaturation _ _⟩

/-- Even on integer charges and two successful A19 tests, the colour
rotation distinguishes the triplet from the three singlets. -/
theorem colour_test (R : Regulator) (B C : ChiralRegulator.Background) :
    A19.polarization rest rest exampleList ∧ Allowed exampleList ∧
    ¬ consistent R B C exampleList := by
  obtain ⟨ok,a,b,fail⟩ := colour_obstruction R B C
  exact ⟨flat_test (FluxPump.necessary a) (FluxPump.necessary b),ok,fail⟩

/-- The two measured limits can hold although neither array ever
has an exactly balancing electric flux, even at one finite size. -/
theorem irrational_test :
    A19.polarization rest rest irrationalList ∧ Allowed irrationalList ∧
    ¬ FluxPump.admits irrationalList 0 0 ∧ ¬ FluxPump.admits irrationalList 0 1 := by
  obtain ⟨ok,a,b,fail⟩ := rounding_obstruction rest rest
  exact ⟨flat_test ((flat_iff _ _ _).mp a) ((flat_iff _ _ _).mp b),ok,fail⟩

/-- Returning to the initial phase after a positive whole number
of turns implies that the corresponding charge has a denominator.
Different components need not return after the same number of turns. -/
theorem integral_of_period {q : ℝ} {m : ℕ}
    (h : rotation q (2 * Real.pi * area m) = 1) : integral m q := by
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z,?_⟩
  have e := congrArg Complex.im hz
  simp only [Complex.mul_im,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at e
  norm_num at e
  apply mul_right_cancel₀ Real.pi_ne_zero
  linarith

theorem flux_of_periods {A B : ArrayProbe} (test : A19.polarization A B l)
    (closed : ∀ k ∈ l, ∃ m, rotation k.Y (2 * Real.pi * area m) = 1) :
    FluxPump.admits l 0 0 ∧ FluxPump.admits l 0 1 := by
  apply chiral_flux_balance _ test
  intro k hk
  obtain ⟨m,h⟩ := closed k hk
  exact ⟨m,integral_of_period h⟩

section Detectors
variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : ModelOperations.Operations W}
  (D : TransitionMeter.Meter O)

theorem detector_sources {A B : ArrayProbe} (test : A19.polarization A B l)
    (closed : ∀ k ∈ l, ∃ m, rotation k.Y (2 * Real.pi * area m) = 1) :
    FrameDetector.probe D l 0 ∧ FrameDetector.probe D l 1 := by
  obtain ⟨left,right⟩ := flux_of_periods test closed
  exact ⟨(FrameDetector.gauss D l 0).mpr left,(FrameDetector.gauss D l 1).mpr right⟩

theorem detector_obstruction :
    A19.polarization rest rest irrationalList ∧
    ¬ FrameDetector.probe D irrationalList 0 ∧ ¬ FrameDetector.probe D irrationalList 1 := by
  obtain ⟨lab,_,left,right⟩ := irrational_test
  exact ⟨lab,fun h => left ((FrameDetector.gauss D _ _).mp h),
    fun h => right ((FrameDetector.gauss D _ _).mp h)⟩

end Detectors

end
end FromAxioms.ChiralArrays
