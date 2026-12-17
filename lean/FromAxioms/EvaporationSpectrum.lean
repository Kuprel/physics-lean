import FromAxioms.HawkingFlux
import FromAxioms.ScalarLuminosity
import FromAxioms.Scales
import FromAxioms.EvaporationFlux

/-!
# A definite asymptotic field content and its stationary reference flux

Use a neutral minimally coupled massless real scalar and the two parity
sectors of linearized gravity. All are bosonic. The radial scattering
problem is written in units of GM. The dimensionless frequency is x.
The regular transmitted packet and its matching to the partial wave are
explicit scattering obligations. The occupation is defined by packet
counts, with no thermal distribution in its definition.
-/

namespace FromAxioms.EvaporationSpectrum
open Filter CollapseRays HawkingFlux MeasureTheory
open RindlerProduct (Test coefficient)
open scoped Topology ComplexConjugate
noncomputable section

structure Constants where
  G : ℝ
  hbar : ℝ
  gravity : 0 < G
  quantum : 0 < hbar

def Constants.planck (c : Constants) := Real.sqrt (c.hbar / c.G)

def Constants.temperature (c : Constants) (m : ℝ) := Scales.temperature c.G c.hbar 1 1 m

theorem Constants.temperature_eq (c : Constants) (m : ℝ) :
    c.temperature m = c.hbar / (8 * Real.pi * c.G * m) := by
  simp [Constants.temperature, Scales.temperature]

theorem Constants.planck_pos (c : Constants) : 0 < c.planck :=
  Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)

inductive Species
  | scalar
  | axial
  | polar
  deriving DecidableEq

instance : Fintype Species :=
  ⟨{.scalar,.axial,.polar}, fun s => by cases s <;> simp⟩

def Species.minimum : Species → ℕ
  | .scalar => 0
  | .axial | .polar => 2

/-- The scalar, Regge-Wheeler and Zerilli potentials at GM = 1. -/
def potential (s : Species) (l : ℕ) (r : ℝ) :=
  match s with
  | .scalar => RadialFlux.potential 1 1 l r
  | .axial => (1 - 2 / r) * ((l : ℝ) * (l + 1) / r ^ 2 - 6 / r ^ 3)
  | .polar =>
      let u := ((l : ℝ) - 1) * (l + 2) / 2
      (1 - 2 / r) * (2 * u ^ 2 * (u + 1) * r ^ 3 + 6 * u ^ 2 * r ^ 2 +
        18 * u * r + 18) / (r ^ 3 * (u * r + 3) ^ 2)

/-- The angular index counts one magnetic mode before summing over m.
For the gravitational fields the wave and the packet refer to the
corresponding gauge-invariant master variable. -/
structure Wave (s : Species) (l : ℕ) (x : ℝ) where
  r : ℝ → ℝ
  exterior : ∀ u, 2 < r u
  tortoise : ∀ u, r u + 2 * Real.log (r u / 2 - 1) = u
  f : ℝ → ℂ
  p : ℝ → ℂ
  T : ℂ
  R : ℂ
  first : ∀ u, HasDerivAt f (p u) u
  second : ∀ u, HasDerivAt p (((potential s l (r u) - x ^ 2 : ℝ) : ℂ) * f u) u
  incident : Tendsto (RadialFlux.incoming x f p) atTop (𝓝 1)
  reflected : Tendsto (RadialFlux.outgoing x f p) atTop (𝓝 R)
  transmitted : Tendsto (RadialFlux.incoming x f p) atBot (𝓝 T)
  no_source : Tendsto (RadialFlux.outgoing x f p) atBot (𝓝 0)
  packet : Test
  ray : Trace (2 * 1 * 1)
  regular : Regular
  normalized : coefficient packet (-freq 1 1 x) ≠ 0
  oriented : coefficient packet (freq 1 1 x) = 0
  match_packet : ∀ q, |q| = freq 1 1 x →
    coefficient ray.limit q = conj T * coefficient packet q

namespace Wave
variable {s : Species} {l : ℕ} {x : ℝ} (w : Wave s l x)

def Γ := ‖w.T‖ ^ 2

theorem transmission (hx : 0 < x) : w.Γ = 1 - ‖w.R‖ ^ 2 ∧ w.Γ ∈ Set.Icc (0 : ℝ) 1 :=
  RadialFlux.balance (V := fun u => potential s l (w.r u))
    hx w.first w.second w.incident w.reflected w.transmitted w.no_source

/-- The scalar packet is also a channel of the repository's original
Schwarzschild packet calculation. -/
def scalarChannel (v : Wave .scalar l x) : HawkingFlux.Channel 1 1 x l where
  packet := v.packet
  trace := v.ray
  r := v.r
  f := v.f
  p := v.p
  T := v.T
  R := v.R
  first := v.first
  second := v.second
  incident := v.incident
  reflected := v.reflected
  transmitted := v.transmitted
  no_source := v.no_source
  nonzero := v.normalized
  oriented := v.oriented
  scatter := v.match_packet

def detector (a b c : ℝ → ℂ) (t : ℝ) :=
  HawkingFlux.count w.regular w.ray (freq 1 1 x) a b c t /
    ‖coefficient w.packet (-freq 1 1 x)‖ ^ 2

/-- The static Planck factor follows from the near-horizon packet
calculation. The incident annihilation amplitudes are arbitrary. -/
theorem detected (hx : 0 < x) (a b c : ℝ → ℂ) :
    Tendsto (w.detector a b c) atTop (𝓝 (w.Γ / (Real.exp (8 * Real.pi * x) - 1))) := by
  have hs : 0 < freq 1 1 x := by unfold freq; positivity
  have hz : coefficient w.ray.limit (freq 1 1 x) = 0 := by
    rw [w.match_packet _ (abs_of_pos hs), w.oriented, mul_zero]
  have h := HawkingFlux.packet_limit (G := 1) (M := 1) w.regular w.ray
    one_pos one_pos hx a b c hz
  rw [w.match_packet _ (abs_neg _ |>.trans (abs_of_pos hs)), norm_mul, Complex.norm_conj,
    mul_pow] at h
  have ht := h.div_const (‖coefficient w.packet (-freq 1 1 x)‖ ^ 2)
  rw [div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr w.normalized)),
    show 8 * Real.pi * 1 * 1 * x = 8 * Real.pi * x by ring] at ht
  exact ht

theorem scalar_detected (v : Wave .scalar l x) (hx : 0 < x) (a b c : ℝ → ℂ) :
    Tendsto (v.detector a b c) atTop (𝓝 (v.Γ / (Real.exp (8 * Real.pi * x) - 1))) := by
  have h := (v.scalarChannel.hawking v.regular one_pos one_pos hx a b c).1
  rw [mul_one, mul_one] at h
  exact h

private theorem radial_coordinate {a b : ℝ} (ha : 2 < a) (hb : 2 < b)
    (h : a + 2 * Real.log (a / 2 - 1) = b + 2 * Real.log (b / 2 - 1)) : a = b := by
  rcases lt_trichotomy a b with h₁ | h₁ | h₁
  · have hm := Real.log_lt_log (by linarith : 0 < a / 2 - 1)
      (by linarith : a / 2 - 1 < b / 2 - 1)
    linarith
  · exact h₁
  · have hm := Real.log_lt_log (by linarith : 0 < b / 2 - 1)
      (by linarith : b / 2 - 1 < a / 2 - 1)
    linarith

/-- The difference of two normalized scattering solutions has no
incoming flux on either side. Its two outgoing amplitudes must vanish. -/
theorem unique_scattering (v : Wave s l x) (hx : 0 < x) : w.T = v.T ∧ w.R = v.R := by
  have herr (u : ℝ) : v.r u = w.r u :=
    radial_coordinate (v.exterior u) (w.exterior u) ((v.tortoise u).trans (w.tortoise u).symm)
  let f := w.f - v.f
  let p := w.p - v.p
  have hd (u : ℝ) : HasDerivAt f (p u) u := (w.first u).sub (v.first u)
  have hp (u : ℝ) : HasDerivAt p (((potential s l (w.r u) - x ^ 2 : ℝ) : ℂ) * f u) u := by
    have h := (w.second u).sub (v.second u)
    rw [herr, ← mul_sub] at h
    exact h
  have hc : RadialFlux.flux x f p = fun _ => RadialFlux.flux x f p 0 := by
    funext u
    have h := RadialFlux.conserved (V := fun z => potential s l (w.r z)) hd hp u 0
    rw [RadialFlux.diagonal hx, RadialFlux.diagonal hx] at h
    exact Complex.ofReal_injective (mul_left_cancel₀ (by simp [Complex.I_ne_zero,hx.ne']) h)
  have hi : RadialFlux.incoming x f p =
      RadialFlux.incoming x w.f w.p - RadialFlux.incoming x v.f v.p := by
    funext u
    simp only [RadialFlux.incoming, f, p, Pi.sub_apply]
    ring
  have ho : RadialFlux.outgoing x f p =
      RadialFlux.outgoing x w.f w.p - RadialFlux.outgoing x v.f v.p := by
    funext u
    simp only [RadialFlux.outgoing, f, p, Pi.sub_apply]
    ring
  have htop : Tendsto (RadialFlux.flux x f p) atTop (𝓝 (-(‖w.R - v.R‖ ^ 2))) := by
    unfold RadialFlux.flux
    rw [hi, ho]
    simpa using! ((w.incident.sub v.incident).norm.pow 2).sub
      ((w.reflected.sub v.reflected).norm.pow 2)
  have hbot : Tendsto (RadialFlux.flux x f p) atBot (𝓝 (‖w.T - v.T‖ ^ 2)) := by
    unfold RadialFlux.flux
    rw [hi, ho]
    simpa using! ((w.transmitted.sub v.transmitted).norm.pow 2).sub
      ((w.no_source.sub v.no_source).norm.pow 2)
  rw [hc] at htop hbot
  have he := (tendsto_nhds_unique hbot tendsto_const_nhds).trans
    (tendsto_nhds_unique htop tendsto_const_nhds).symm
  have ht : ‖w.T - v.T‖ ^ 2 = 0 := by linarith [sq_nonneg ‖w.R - v.R‖, sq_nonneg ‖w.T - v.T‖]
  have hr : ‖w.R - v.R‖ ^ 2 = 0 := by linarith
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hr))⟩

end Wave

structure Bath where
  wave : ∀ (s : Species) (l : ℕ) (x : ℝ), s.minimum ≤ l ∧ 0 < x → Wave s l x

namespace Bath
variable (B : Bath)

def Γ (s : Species) (l : ℕ) (x : ℝ) :=
  if h : s.minimum ≤ l ∧ 0 < x then (B.wave s l x h).Γ else 0

def stationary (s : Species) (l : ℕ) (x : ℝ) :=
  if h : s.minimum ≤ l ∧ 0 < x then
    (atTop : Filter ℝ).limUnder ((B.wave s l x h).detector 0 0 0)
  else 0

def combined (l : ℕ) (x : ℝ) := ∑ s, B.Γ s l x

theorem transmission_unique (C : Bath) : B.Γ = C.Γ := by
  funext s l x
  unfold Γ
  split
  · next h =>
    rw [Wave.Γ, Wave.Γ, ((B.wave s l x h).unique_scattering (C.wave s l x h) h.2).1]
  · rfl

theorem range (s : Species) (l : ℕ) (x : ℝ) : B.Γ s l x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold Γ
  split
  · next h => exact ((B.wave s l x h).transmission h.2).2
  · exact ⟨le_rfl, zero_le_one⟩

theorem stationary_eq (s : Species) (l : ℕ) (x : ℝ) :
    B.stationary s l x = B.Γ s l x / (Real.exp (8 * Real.pi * x) - 1) := by
  unfold stationary Γ
  split
  · next h => exact ((B.wave s l x h).detected h.2 0 0 0).limUnder_eq
  · rw [zero_div]

theorem thermal (c : Constants) {m : ℝ} (hm : 0 < m) (s : Species) (l : ℕ) (ω : ℝ) :
    B.stationary s l (c.G * m * ω) =
      B.Γ s l (c.G * m * ω) / (Real.exp (c.hbar * ω / c.temperature m) - 1) := by
  have hg := c.gravity
  have hh := c.quantum
  rw [B.stationary_eq, c.temperature_eq,
    show c.hbar * ω / (c.hbar / (8 * Real.pi * c.G * m)) =
      8 * Real.pi * (c.G * m * ω) by field_simp]

def counts (r : ℝ) (l : ℕ) (ω : ℝ) := ∑ s, B.stationary s l (r * ω)

theorem energy_eq (ℏ r : ℝ) :
    ScalarLuminosity.energy ℏ (B.counts r) = EvaporationFlux.energy B.combined ℏ r := by
  funext l ω
  simp only [ScalarLuminosity.energy, counts, B.stationary_eq, ← Finset.sum_div, combined,
    EvaporationFlux.energy]

end Bath

/-- Absolute convergence of the reference power and a nonvanishing flux.
No value of the coefficient is entered by hand. -/
structure FinitePower (B : Bath) (κ : ℝ) : Prop where
  integrable : ∀ l, IntegrableOn (EvaporationFlux.profile B.combined l) (Set.Ioi 0)
  angular : HasSum (EvaporationFlux.mode (EvaporationFlux.profile B.combined)) κ
  positive : 0 < κ

variable {B : Bath} {κ : ℝ}

theorem FinitePower.unique {C : Bath} {κ' : ℝ} (h : FinitePower B κ) (h' : FinitePower C κ') :
    κ = κ' := by
  have ht := h.angular
  have hc : B.combined = C.combined := by
    funext l x
    simp only [Bath.combined, B.transmission_unique C]
  rw [hc] at ht
  exact ht.unique h'.angular

theorem FinitePower.power (h : FinitePower B κ) (ℏ : ℝ) {r : ℝ} (hr : 0 < r) :
    (∀ l, IntegrableOn (ScalarLuminosity.energy ℏ (B.counts r) l) (Set.Ioi 0)) ∧
    HasSum (ScalarLuminosity.power ℏ (B.counts r)) (ℏ / r ^ 2 * κ) := by
  change (∀ l, IntegrableOn (ScalarLuminosity.energy ℏ (B.counts r) l) (Set.Ioi 0)) ∧
    HasSum (EvaporationFlux.mode (ScalarLuminosity.energy ℏ (B.counts r))) _
  rw [B.energy_eq]
  exact EvaporationFlux.power B.combined hr h.integrable h.angular

theorem FinitePower.packets (h : FinitePower B κ) (ℏ : ℝ) {r δ : ℝ} {n : ℕ}
    (hr : 0 < r) (hd : 0 < δ) (hn : 0 < n) :
    (∀ L : ℕ, Tendsto (fun k => ∑ l ∈ Finset.range L,
      ScalarLuminosity.band δ n ℏ (B.counts r) l k) atTop
        (𝓝 (∑ l ∈ Finset.range L, ScalarLuminosity.power ℏ (B.counts r) l))) ∧
    Tendsto (fun L => ∑ l ∈ Finset.range L, ScalarLuminosity.power ℏ (B.counts r) l)
      atTop (𝓝 (ℏ / r ^ 2 * κ)) := by
  obtain ⟨hi, hs⟩ := h.power ℏ hr
  exact ⟨(ScalarLuminosity.luminosity hd hn hi hs.summable).1, hs.tendsto_sum_nat⟩

end
end FromAxioms.EvaporationSpectrum

/-!
## The incoming state and the affine-frequency creation amplitudes

The incident modes are tested on the prepared microscopic state. Their
one-particle Gram matrix follows from the vacuum and commutator tests.
The two coefficients multiplying those vectors are Klein-Gordon
projections on the two sides of the regular cut. No condition below
specifies a temperature or a particle occupation for the output.
-/

namespace FromAxioms.EvaporationPackets
open Filter CollapseQuanta EvaporationSpectrum
open RindlerProduct (coefficient)
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
    (p : ∀ n, E n) (A : ∀ n, Bool → E n →L[ℂ] E n)

def excitation (i : Bool) (n : ℕ) := (A n i).adjoint (p n)

/-- Only the two incoming packet modes on the prepared states are
tested. A finite-cutoff commutation relation on all vectors would be
too strong for bounded operators. -/
structure Vacuum : Prop where
  empty : ∀ i, Tendsto (fun n => ‖A n i (p n)‖) atTop (𝓝 0)
  commutator : ∀ i j, Tendsto (fun n =>
    ⟪p n, A n i ((A n j).adjoint (p n)) - (A n j).adjoint (A n i (p n))⟫_ℂ)
      atTop (𝓝 (if i = j then 1 else 0))

namespace Vacuum

variable {p A} (h : Vacuum p A)
include h

theorem gram (i j : Bool) :
    Tendsto (fun n => ⟪excitation p A i n, excitation p A j n⟫_ℂ)
      atTop (𝓝 (if i = j then 1 else 0)) := by
  have hz : Tendsto (fun n => ⟪A n j (p n), A n i (p n)⟫_ℂ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (h.empty j).mul (h.empty i)
    rw [zero_mul] at ht
    exact tendsto_const_nhds.squeeze ht (fun _ => norm_nonneg _)
      (fun _ => norm_inner_le_norm _ _)
  have ht := (h.commutator i j).add hz
  simp only [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, sub_add_cancel,
    add_zero] at ht
  simp only [excitation, ContinuousLinearMap.adjoint_inner_left]
  exact ht

theorem unit (i : Bool) :
    Tendsto (fun n => ‖excitation p A i n‖ ^ 2) atTop (𝓝 1) := by
  have ht := (Complex.continuous_re.tendsto _).comp (h.gram i i)
  have he (n : ℕ) : (⟪excitation p A i n,excitation p A i n⟫_ℂ).re =
      ‖excitation p A i n‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Function.comp_def, if_true, Complex.one_re, he] using ht

theorem pair_limit {a b : ℕ → ℂ} {c d : ℂ}
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 d)) :
    Tendsto (fun n => ‖a n • excitation p A false n + b n • excitation p A true n‖ ^ 2)
      atTop (𝓝 (‖c‖ ^ 2 + ‖d‖ ^ 2)) := by
  have hg : Tendsto (fun n => ⟪excitation p A false n, excitation p A true n⟫_ℂ)
      atTop (𝓝 0) := by simpa using h.gram false true
  have hm := (Complex.continuous_re.tendsto _).comp (hb.mul (ha.star.mul hg))
  have ht := (((ha.norm.pow 2).mul (h.unit false)).add (hm.const_mul 2)).add
    ((hb.norm.pow 2).mul (h.unit true))
  simpa only [norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, inner_smul_left, inner_smul_right,
    Function.comp_def, Complex.star_def, mul_one, mul_zero, Complex.zero_re, add_zero] using! ht

end Vacuum

variable {s : Species} {l : ℕ} {x : ℝ} (w : Wave s l x)

def right (t : ℝ) := CollapseQuanta.positive (HawkingFlux.freq 1 1 x) (w.ray.shell t)
def left (t : ℝ) := CollapseQuanta.partner (HawkingFlux.freq 1 1 x) (w.ray.shell t)
def incident := coefficient w.packet (-HawkingFlux.freq 1 1 x)

theorem projections (hx : 0 < x) :
    ∃ c d : ℂ, Tendsto (right w) atTop (𝓝 c) ∧ Tendsto (left w) atTop (𝓝 d) := by
  let k := HawkingFlux.freq 1 1 x
  have hk : 0 < k := by unfold k HawkingFlux.freq; positivity
  have hr : 0 < (2 * 1 * 1 : ℝ) := by norm_num
  have h₁ := (w.ray.spectrum hr k).const_mul (RindlerMixing.α k : ℂ)
  have h₂ := ((w.ray.spectrum hr (-k)).const_mul (RindlerMixing.β k : ℂ)).neg
  refine ⟨_,_, h₁.congr' ?_, h₂.congr' ?_⟩
  · filter_upwards with t
    have hz : coefficient 0 (-k) = 0 := by simp [coefficient, Real.fourier_real_eq]
    simpa only [right, CollapseQuanta.positive, hz, mul_zero, sub_zero, Bool.not_false] using
      (RindlerMixing.projection hk false (w.ray.shell t) 0).symm
  · filter_upwards with t
    have hz : coefficient 0 k = 0 := by simp [coefficient, Real.fourier_real_eq]
    simpa only [left, CollapseQuanta.partner, hz, mul_zero, zero_sub, Bool.not_true] using
      (RindlerMixing.projection hk true 0 (w.ray.shell t)).symm

/-- A regular two-point correction contributes zero to the limiting
occupation. The normalization here is the measured incident amplitude. -/
theorem projection_power (hx : 0 < x) :
    Tendsto (fun t => (‖right w t‖ ^ 2 + ‖left w t‖ ^ 2) / ‖incident w‖ ^ 2) atTop
      (𝓝 (w.Γ / (Real.exp (8 * Real.pi * x) - 1))) := by
  have h := (w.detected hx 0 0 0).sub ((w.regular.small w.ray (by norm_num)).div_const
    (‖incident w‖ ^ 2))
  simpa only [Wave.detector, HawkingFlux.count, occupation, vacuum, incident, right, left,
    add_div, add_sub_cancel_right, zero_div, sub_zero] using h

/-- Ideal creation part of the pulled-back outgoing detector at the
same cutoff. The time used to resolve the affine cut belongs to the
stationary reference packet and is independent of the retarded time. -/
def pulled (τ : ℕ → ℝ) (n : ℕ) :=
  (incident w)⁻¹ • (right w (τ n) • excitation p A false n +
    left w (τ n) • excitation p A true n)

variable {p A} {τ : ℕ → ℝ}

theorem creation_limit (h : Vacuum p A) (hx : 0 < x) (ht : Tendsto τ atTop atTop) :
    Tendsto (fun n => ‖pulled p A w τ n‖ ^ 2) atTop
      (𝓝 (w.Γ / (Real.exp (8 * Real.pi * x) - 1))) := by
  obtain ⟨c,d,hc,hd⟩ := projections w hx
  have he := tendsto_nhds_unique
    (((hc.norm.pow 2).add (hd.norm.pow 2)).div_const (‖incident w‖ ^ 2))
    (projection_power w hx)
  rw [← he]
  have hm := (h.pair_limit (hc.comp ht) (hd.comp ht)).div_const (‖incident w‖ ^ 2)
  refine hm.congr' (.of_forall fun n => ?_)
  change _ = ‖pulled p A w τ n‖ ^ 2
  unfold pulled
  rw [norm_smul, mul_pow, norm_inv, inv_pow, div_eq_mul_inv, mul_comm]
  rfl

/-- The matching error is measured before squaring the amplitudes. -/
structure Close (a b : ∀ n, E n) (ε error size : ℝ) : Prop where
  small : ∀ᶠ n in atTop, ‖a n - b n‖ ≤ ε * error
  bounded : ∀ᶠ n in atTop, ‖a n‖ + ‖b n‖ ≤ size

omit [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)] in
theorem Close.counts {a b : ∀ n, E n} {ε error size N M : ℝ} (h : Close a b ε error size)
    (ha : Tendsto (fun n => ‖a n‖ ^ 2) atTop (𝓝 N))
    (hb : Tendsto (fun n => ‖b n‖ ^ 2) atTop (𝓝 M)) :
    |N - M| ≤ ε * (error * size) := by
  apply le_of_tendsto (ha.sub hb).abs
  filter_upwards [h.small, h.bounded] with n hn hm
  rw [sq_sub_sq, mul_comm (‖a n‖ + ‖b n‖), abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    ← mul_assoc]
  exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans hn) hm
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hn)

end
end FromAxioms.EvaporationPackets

/-!
## From adiabatic control of the spectrum to an error on the mass

The matching hypothesis bounds departures from the stationary packet
calculation by a summable profile in GMω. The total radiated energy is
an independent time series. Its derivative must be exhausted by partial
waves of increasing bandwidth. The mass equation and cubic estimate are
consequences of these statements and the energy accounting identity.
-/

namespace FromAxioms.EvaporationPower
open Filter MeasureTheory Set EvaporationSpectrum EvaporationFlux
open scoped Topology
noncomputable section

abbrev Spectrum := Species → ℕ → ℝ → ℝ

def counts (N : Spectrum) (l : ℕ) (ω : ℝ) := ∑ s, N s l ω

def shape (A : Spectrum) (l : ℕ) (x : ℝ) := x * counts A l x

/-- The normalization fixes the scale of ε. The shape can differ
arbitrarily from the stationary spectrum. -/
structure Envelope (A : Spectrum) (κ : ℝ) : Prop where
  positive : ∀ s l x, 0 < x → 0 ≤ A s l x
  finite : ∀ l, IntegrableOn (shape A l) (Ioi 0)
  angular : HasSum (mode (shape A)) κ

def Matches (B : Bath) (A N : Spectrum) (r ε : ℝ) : Prop :=
  ∀ s l ω, 0 < ω →
    |N s l ω - B.stationary s l (r * ω)| ≤ ε * A s l (r * ω)

/-- Take the bandwidth to infinity at fixed angular cutoff, then
remove the angular cutoff. P is read from total outgoing energy. -/
structure Exhausts (N : Spectrum) (ℏ P : ℝ) : Prop where
  finite : ∀ l, IntegrableOn (ScalarLuminosity.energy ℏ (counts N) l) (Ioi 0)
  bands : ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → ℝ,
    (∀ L, Tendsto (fun k => ∑ l ∈ Finset.range L,
       ScalarLuminosity.band δ n ℏ (counts N) l k) atTop (𝓝 (f L))) ∧ Tendsto f atTop (𝓝 P)

variable {A N : Spectrum} {B : Bath} {κ ℏ r ε P : ℝ}

theorem Matches.energy_bound (hm : Matches B A N r ε) (hh : 0 < ℏ) (hr : 0 < r)
    (l : ℕ) {ω : ℝ} (hw : 0 < ω) :
    ‖ScalarLuminosity.energy ℏ (counts N) l ω -
      ScalarLuminosity.energy ℏ (B.counts r) l ω‖ ≤ scaled (ε * ℏ) r (shape A) l ω := by
  unfold ScalarLuminosity.energy counts Bath.counts
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Real.norm_of_nonneg (mul_pos hh hw).le]
  have hb := (norm_sum_le Finset.univ (fun s => N s l ω - B.stationary s l (r * ω))).trans
    (Finset.sum_le_sum (g := fun s => ε * A s l (r * ω)) fun s _ => by
      rw [Real.norm_eq_abs]
      exact hm s l ω hw)
  refine (mul_le_mul_of_nonneg_left hb (mul_pos hh hw).le).trans_eq ?_
  unfold scaled shape counts
  rw [← Finset.mul_sum]
  field_simp

private theorem integral_error {f g h : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0))
    (hb : ∀ x, 0 < x → ‖f x - g x‖ ≤ h x) :
    ‖(∫ x in Ioi (0 : ℝ), f x) - ∫ x in Ioi (0 : ℝ), g x‖ ≤
       ∫ x in Ioi (0 : ℝ), h x := by
  rw [← integral_sub hf hg]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae (hf.sub hg).norm hh ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with x hx
  exact hb x hx

private theorem mode_error {f g h : ℕ → ℝ → ℝ} (l : ℕ)
    (hf : IntegrableOn (f l) (Ioi 0)) (hg : IntegrableOn (g l) (Ioi 0))
    (hh : IntegrableOn (h l) (Ioi 0)) (hb : ∀ x, 0 < x → ‖f l x - g l x‖ ≤ h l x) :
    ‖mode f l - mode g l‖ ≤ mode h l := by
  unfold mode
  rw [← sub_div, ← mul_sub, norm_div, norm_mul, Real.norm_of_nonneg (by positivity :
    0 ≤ 2 * (l : ℝ) + 1), Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integral_error hf hg hh hb) (by positivity)) (by positivity)

theorem Exhausts.power_eq (he : Exhausts N ℏ P)
    (hs : Summable (ScalarLuminosity.power ℏ (counts N))) :
    HasSum (ScalarLuminosity.power ℏ (counts N)) P := by
  obtain ⟨δ, hd, n, hn, f, hf, h⟩ := he.bands
  have ht := (ScalarLuminosity.luminosity hd hn he.finite hs).1
  have hx : (fun L => ∑ l ∈ Finset.range L, ScalarLuminosity.power ℏ (counts N) l) = f :=
    funext fun L => tendsto_nhds_unique (ht L) (hf L)
  exact hs.hasSum_iff.mpr (tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (hx.symm ▸ h))

theorem power_error (hc : FinitePower B κ) (ha : Envelope A κ) (hh : 0 < ℏ)
    (hr : 0 < r) (hm : Matches B A N r ε) (he : Exhausts N ℏ P) :
    |P - ℏ / r ^ 2 * κ| ≤ ε * (ℏ / r ^ 2 * κ) := by
  obtain ⟨hi, hs⟩ := hc.power ℏ hr
  obtain ⟨hx, ht⟩ := scaled_power (ℏ := ε * ℏ) _ hr ha.finite ha.angular
  have hbound (l : ℕ) : ‖ScalarLuminosity.power ℏ (counts N) l -
      ScalarLuminosity.power ℏ (B.counts r) l‖ ≤ mode (scaled (ε * ℏ) r (shape A)) l :=
    mode_error l (he.finite l) (hi l) (hx l) fun _ hw => hm.energy_bound hh hr l hw
  have hy := (ht.summable.of_norm_bounded hbound).add hs.summable
  simp only [sub_add_cancel] at hy
  have hu := ((he.power_eq hy).sub hs).norm_le_of_bounded ht hbound
  rw [Real.norm_eq_abs] at hu
  exact hu.trans_eq (by ring)

theorem relative_error (hc : FinitePower B κ) (ha : Envelope A κ) (hh : 0 < ℏ)
    (hr : 0 < r) (hm : Matches B A N r ε) (he : Exhausts N ℏ P) :
    |P / (ℏ / r ^ 2 * κ) - 1| ≤ ε := by
  have hp := mul_pos (div_pos hh (sq_pos_of_pos hr)) hc.positive
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact power_error hc ha hh hr hm he

/-- E is the limit of the microscopic outgoing energy readout.
All hypotheses refer to the fixed interval in which the geometry is slow. -/
structure Episode (c : Constants) (B : Bath) (A : Spectrum) (κ ε a b : ℝ)
    (M E : ℝ → ℝ) (N : ℝ → Spectrum) : Prop where
  duration : a < b
  reference : FinitePower B κ
  control : Envelope A κ
  continuous : ContinuousOn M (Icc a b)
  positive : ∀ t ∈ Ioo a b, 0 < M t
  accounting : ∃ initial : ℝ, ∀ t ∈ Icc a b, M t + E t = initial
  smooth : ∀ t ∈ Ioo a b, DifferentiableAt ℝ E t
  comparison : ∀ t ∈ Ioo a b, Matches B A (N t) (c.G * M t) ε
  exhaustive : ∀ t ∈ Ioo a b, Exhausts (N t) c.hbar (deriv E t)

namespace Episode

variable {c : Constants} {a b : ℝ} {M E : ℝ → ℝ} {N : ℝ → Spectrum}
    (h : Episode c B A κ ε a b M E N)

include h

theorem balance {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt M (-deriv E t) t := by
  obtain ⟨m, hm⟩ := h.accounting
  have hd := HasDerivAt.const_sub m (h.smooth t ht).hasDerivAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact eq_sub_of_add_eq (hm s (Ioo_subset_Icc_self hs))

theorem mass_rate {t : ℝ} (ht : t ∈ Ioo a b) :
    |deriv M t + c.hbar / (c.G * M t) ^ 2 * κ| ≤ ε * (c.hbar / (c.G * M t) ^ 2 * κ) := by
  rw [(h.balance ht).deriv, neg_add_eq_sub, abs_sub_comm]
  exact power_error h.reference h.control c.quantum (mul_pos c.gravity (h.positive t ht))
    (h.comparison t ht) (h.exhaustive t ht)

theorem cubic :
    let q := c.hbar * κ / c.G ^ 2
    |M b ^ 3 - M a ^ 3 + 3 * q * (b - a)| ≤ 3 * |q| * ε * (b - a) := by
  let P (t : ℝ) := c.hbar / (c.G * M t) ^ 2 * κ
  let d (t : ℝ) := deriv E t / P t - 1
  refine mass_change B.combined (P := P) (δ := d) c.gravity h.duration h.reference.integrable
    h.reference.angular h.continuous h.positive ?_ ?_ ?_
  · intro t ht
    exact (EvaporationFlux.power B.combined (mul_pos c.gravity (h.positive t ht))
      h.reference.integrable h.reference.angular).2
  · intro t ht
    have hp : 0 < P t := mul_pos (div_pos c.quantum (sq_pos_of_pos
      (mul_pos c.gravity (h.positive t ht)))) h.reference.positive
    rw [show -P t * (1 + d t) = -deriv E t by
      unfold d
      rw [add_sub_cancel, neg_mul, mul_div_cancel₀ _ hp.ne']]
    exact h.balance ht
  · intro t ht
    exact relative_error h.reference h.control c.quantum (mul_pos c.gravity (h.positive t ht))
      (h.comparison t ht) (h.exhaustive t ht)

end Episode
end
end FromAxioms.EvaporationPower
