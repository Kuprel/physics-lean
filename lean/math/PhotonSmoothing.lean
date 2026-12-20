import math.L2Dominated
import math.PhotonLimits
import math.PhotonRestriction

/-!
# Compact, possibly discontinuous tests for the free Maxwell field

Smooth each entry of the test by the same real normalized bump.
Shrinking its support gives strong convergence of both packets, with
no fixed shape or symmetry required of the bumps. The limit is given
directly by Fourier restriction and agrees with the Schwartz field.
-/
namespace Theory.MaxwellReadings.Smearing
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology SpinFrame MaxwellModes PhotonField FieldPolynomials
open scoped ComplexConjugate

variable {f : Smearing}

/-- A normalized real convolution on every component. -/
def mollify (h : Local f) (ρ : ContDiffBump (0 : Four)) : Test :=
  fun b i j => CompactSmoothing.smooth volume ρ (h.integrable b i j) (h.compact b i j)

theorem ae_limit (h : Local f) (b : Bool) (i j : Fin 2) :
    ∀ᵐ x, Tendsto (fun n => mollify h (CompactSmoothing.bump n) b i j x) atTop
      (𝓝 (f b i j x)) :=
  CompactSmoothing.ae_limit (h.integrable b i j) (h.compact b i j)

theorem adjoint_mollify (h : Local f) (ρ : ContDiffBump (0 : Four)) :
    adjointTest (mollify h ρ) = mollify h.adjoint ρ := by
  funext b i j
  apply SchwartzMap.ext
  intro x
  change conj (∫ y, ρ.normed volume y • f (!b) i j (x-y)) =
    ∫ y, ρ.normed volume y • conj (f (!b) i j (x-y))
  rw [← integral_conj]
  simp [Complex.real_smul]

def factor (ρ : ContDiffBump (0 : Four)) (q : Four) : ℂ :=
  CompactSmoothing.multiplier volume (character q) ρ

theorem symbol_mollify (h : Local f) (ρ : ContDiffBump (0 : Four))
    (b : Bool) (i j : Fin 2) (q : Four) :
    symbol (mollify h ρ b i j) q = factor ρ q * value (f b i j) q := by
  rw [symbol_integral]
  exact CompactSmoothing.factor volume (character q) ρ (continuous_char q) (norm_char q)
    (add_char q) (h.integrable b i j) (h.compact b i j)

theorem amplitude_mollify (h : Local f) (ρ : ContDiffBump (0 : Four)) (b : Bool) (p : Point) :
    amplitude (mollify h ρ) b 1 p = factor ρ (cone p) * response f b p := by
  simp only [amplitude_terms, symbol_mollify, response, Finset.mul_sum, mul_assoc]

def mode (h : ∀ b, MemLp (response f b) 2 MaxwellPackets.μ) : Modes :=
  WithLp.toLp 2 (fun b => (h b).toLp _)

def data (h : Admissible f) : PacketLimit.Data := (mode h.positive, mode h.negative)

def field (h : Admissible f) : Operator := PacketLimit.smear (data h)

theorem mode_value (h : ∀ b, MemLp (response f b) 2 MaxwellPackets.μ) (b : Bool) :
    ⇑(mode h b) =ᵐ[MaxwellPackets.μ] response f b := (h b).coeFn_toLp

variable {ι : Type*} {l : Filter ι} {ρ : ι → ContDiffBump (0 : Four)}

theorem factor_limit (hr : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) (q : Four) :
    Tendsto (fun i => factor (ρ i) q) l (𝓝 1) :=
  CompactSmoothing.multiplier_limit volume (character q) hr (continuous_char q)
    (by simp [character])

variable [l.IsCountablyGenerated]

theorem mode_limit (h : Admissible f) (hr : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) :
    Tendsto (fun i => packet (mollify h.toLocal (ρ i))) l (𝓝 (mode h.positive)) := by
  refine ((PiLp.continuous_toLp 2 (fun _ : Bool => MaxwellPackets.H)).tendsto
    (fun b => (h.positive b).toLp _)).comp (f := fun i => launch (mollify h.toLocal (ρ i)))
    (tendsto_pi_nhds.mpr fun b => ?_)
  refine L2Dominated.multiplier (r := fun i p => factor (ρ i) (cone p)) (fun i => ?_)
    (mode_value h.positive b)
    (fun i p => CompactSmoothing.norm_multiplier volume _ (norm_char _) (ρ i))
    (fun p => factor_limit hr (cone p))
  filter_upwards [launch_value (mollify h.toLocal (ρ i)) b] with p hp
  exact hp.trans (amplitude_mollify _ _ _ _)

/-- The common limit is independent of the shrinking family. -/
theorem packet_limit (h : Admissible f) (hr : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) :
    Tendsto (fun i => PacketLimit.packets (mollify h.toLocal (ρ i))) l (𝓝 (data h)) := by
  simp only [PacketLimit.packets, adjoint_mollify]
  exact (mode_limit h hr).prodMk_nhds (mode_limit h.adjoint hr)

theorem correlations {J : Type*} {F : J → Smearing} (h : ∀ j, Admissible (F j))
    (hr : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) (w : List J) :
    Tendsto (fun i => correlation photon (w.map (fun j => mollify (h j).toLocal (ρ i)))) l
      (𝓝 (vacuum ((w.map (fun j => field (h j))).prod 1))) :=
  PacketLimit.correlations (F := fun i j => mollify (h j).toLocal (ρ i))
    (X := fun j => data (h j)) (fun j => packet_limit (h j) hr) w

def raw (g : Test) : Smearing := fun b i j => g b i j

theorem raw_response (g : Test) (b : Bool) : response (raw g) b = amplitude g b 1 := by
  funext p
  simp only [response, value, raw, amplitude_terms, symbol_integral]

theorem raw_admissible (g : Test) (hc : ∀ b i j, HasCompactSupport (g b i j)) :
    Admissible (raw g) :=
  of_contDiff (fun b i j => (g b i j).smooth _) hc

theorem raw_mode (g : Test) (h : ∀ b, MemLp (response (raw g) b) 2 MaxwellPackets.μ) :
    mode h = packet g := by
  apply PiLp.ext
  intro b
  apply Lp.ext
  exact (mode_value h b).trans (by rw [raw_response]; exact EventuallyEq.symm (launch_value g b))

theorem on_test (g : Test) (h : Admissible (raw g)) : field h = strengthField photon g := by
  rw [field, ← PacketLimit.on_test]
  exact congrArg PacketLimit.smear (Prod.ext (raw_mode g h.positive)
    (raw_mode (adjointTest g) h.negative))

/-- The union of the closed supports of the eight entries. -/
def region (f : Smearing) : Set Four := ⋃ b, ⋃ i, ⋃ j, tsupport (f b i j)

theorem compact_region (h : Local f) : IsCompact (region f) :=
  isCompact_iUnion fun b => isCompact_iUnion fun i =>
    isCompact_iUnion fun j => (h.compact b i j).isCompact

theorem near_region (h : Local f) (η : ContDiffBump (0 : Four)) {x : Four}
    (hx : occupied (mollify h η) x) : ∃ y ∈ region f, dist x y < η.rOut := by
  obtain ⟨b,hb⟩ := hx
  by_contra none
  apply hb
  ext i j
  change mollify h η b i j x = 0
  by_contra ne
  obtain ⟨y,hy,hd⟩ := CompactSmoothing.near (h.integrable b i j) (h.compact b i j) η ne
  exact none ⟨y, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨i,
    Set.mem_iUnion.mpr ⟨j, subset_closure hy⟩⟩⟩, hd⟩

def spacelike (f g : Smearing) : Prop :=
  ∀ x ∈ region f, ∀ y ∈ region g, 0 < SpinStatistics.interval (x-y)

variable {g : Smearing}

/-- Uniform separation for all sufficiently small radii, chosen independently. -/
theorem separation (h : Local f) (k : Local g) (s : spacelike f g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η ζ : ContDiffBump (0 : Four), η.rOut < δ → ζ.rOut < δ →
      separated (mollify h η) (mollify k ζ) := by
  have ho : IsOpen {p : Four × Four | 0 < SpinStatistics.interval (p.1-p.2)} := by
    apply isOpen_lt continuous_const
    unfold SpinStatistics.interval
    fun_prop
  obtain ⟨δ, pos, e⟩ := CompactSmoothing.open_relation (R := fun x y =>
    0 < SpinStatistics.interval (x-y)) (compact_region h) (compact_region k) ho s
  refine ⟨δ, pos, fun η ζ r t x y hx hy => ?_⟩
  obtain ⟨a,ha,da⟩ := near_region h η hx
  obtain ⟨b,hb,db⟩ := near_region k ζ hy
  exact e x y ⟨a,ha,da.trans r⟩ ⟨b,hb,db.trans t⟩

/-- Microcausality on the original finite-particle polynomial domain. -/
theorem locality (h : Admissible f) (k : Admissible g) (s : spacelike f g) :
    Commute (field h) (field k) := by
  obtain ⟨δ, pos, sep⟩ := separation h.toLocal k.toLocal s
  refine PacketLimit.locality (packet_limit h CompactSmoothing.radius)
    (packet_limit k CompactSmoothing.radius) ?_
  filter_upwards [(CompactSmoothing.radius (E := Four)).eventually (gt_mem_nhds pos)] with n hn
  exact sep _ _ hn hn

end
end Theory.MaxwellReadings.Smearing
