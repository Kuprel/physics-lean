# Plan: `given-entropy-flux-bounds` (two conditions on an entropy current), in part

Revised after a skeptic's review. The points adopted are folded into the text below. The points not adopted
are listed, with reasons, in the last section.

## 0. Where things stand

* Box: `map/data-4.js:84`, `k: 'as'`, `d: []`. It cites strominger2004 (Sec. 5.1, conditions i and ii),
  bousso2003b (Sec. III A) and flanagan2000 (Eqs. 1.10, 1.11). Its Lean refs are
  `LightSheets:Beam.Conditions` and `Bekenstein:model_slab`.
* Its only direct user is `light-sheet-entropy-bound` (`data-4.js:97`). Through that box, `light-sheet-record-bound`, `bekenstein-bound`,
  `holographic-theory` and the boxes after them depend on it. That makes 7 results.
* The Lean code (`lean/FromAxioms/LightSheets.lean`, namespace `FromAxioms.LightSheets`):
  `Beam.Evolution` has the fields `flow : ContinuousOn B.s (Icc 0 L)`, `rate : ∀ x ∈ Ioo 0 L, HasDerivAt B.s (B.ds x) x`
  and `gradient : ∀ x ∈ Ioo 0 L, B.ds x ≤ 2 * π / ℏ * B.energy x` (BFM 3.5), besides the geometric fields
  `length`, `riemann`, `einstein-equation-from-action` (`∃ f, contraction (B.R x) - (8πG) • B.T x = f • eta`), `deviation`, `regular`,
  `twistFree`. `Beam.Conditions` adds `initial : B.s 0 ≤ -expansion B.J B.V 0 / (4 * (G * ℏ))`
  (Strominger and Thompson, condition ii). `Evolution.of_empty_cut` covers `s 0 = 0` (BFM 3.6).
  `Conditions.before_cut`, `Conditions.bound` and `light_sheet_bound` give the generalized bound.
  `Bekenstein.modelBeam` is a witness with `s 0 = 0` (`model_conditions`, `model_entropy_pos`, `model_slab`),
  built from a curvature tensor whose tidal matrix is the identity.
* TODO (HEAD, `git show HEAD:TODO.md`). Items are named by their text; the line numbers are those of HEAD.
  * "Light sheets and the gravity argument" (lines 375 to 377): "`given-entropy-flux-bounds`. Give a matter model with a
    differentiable flux and derive `s' ≤ (2π/ℏ) T(k,k)` on each generator. Show when the starting inequality holds
    for cuts with nonzero flux. The empty cut is checked."
  * Priority list item 7 (line 129): "`given-entropy-flux-bounds` (7), in part. Prove the two conditions for a gas or
    fluid in local equilibrium (Flanagan, Marolf and Wald 2000; Bousso, Flanagan and Marolf 2003)."
  * Audit B11-2 (lines 761 to 764): "`given-entropy-flux-bounds`, `given-opposing-light-sheets`, `given-light-sheet-record-crossing`: no witness exists for
    `LightSheets.Beam.Conditions`, `Bekenstein.Slab` or `AreaCapacity.Crossing` with positive entropy." The
    `Beam.Conditions` and `Bekenstein.Slab` parts are already met by `Bekenstein.model_slab` (with
    `model_conditions`, `model_entropy_pos`). Only the `Crossing` part is open, and it is outside this plan.
  * H section, open item **Light sheets** (line 848): "Derive the entropy gradient in `given-entropy-flux-bounds`. ..."

What this plan proves: the matter model is a perfect fluid in local equilibrium on each generator. Both
FMW conditions and the BFM gradient condition follow from named fluid inputs. There is a witness fluid
beam with nonzero flux on the first cut that meets all of `Beam.Conditions`. The starting inequality is shown
to be exactly the bound on arbitrarily short sheets, and when it fails a crude bound with an inflow error term
still holds. A fluid version of the Guedens example shows that the fluid inputs alone cannot give the
generalized bound. Optional M4 proves FMW's Sec. II D: the original (not generalized) bound holds from FMW's
local pair with no starting inequality at all.

What stays assumed: the thermal-scale input (gradients of the fluid are slow on the thermal length). No
paper derives it. FMW and BFM give only order-of-magnitude arguments, and it fails for general matter.

## 1. Sources (all checked on arXiv, journal refs and DOIs from the abs pages; PDFs read)

1. **FMW**: É. É. Flanagan, D. Marolf, R. M. Wald, "Proof of classical versions of the Bousso entropy bound and
   of the generalized second law", Phys. Rev. D 62, 084035 (2000), doi:10.1103/PhysRevD.62.084035,
   arXiv:hep-th/9908070 (read v4). Used:
   * Eqs. (1.10) `(s_a k^a)² ≤ α₁ T_ab k^a k^b`, (1.11) `|k^a k^b ∇_a s_b| ≤ α₂ T_ab k^a k^b`, (1.12)
     `(π α₁)^{1/4} + (α₂/π)^{1/2} = 1`. With ℏ and G restored (abstract): α₁ = 1/(16π) gives `(s·k)² ≤ T_kk/(16π ℏ² G)`,
     α₂ = π/4 gives `|k k ∇ s| ≤ π T_kk/(4ℏ)`.
   * Footnote §§ (p. 5 of the v4 PDF, printed page 5): free massless boson gas, `T_ab = (ρ+p) u_a u_b + p g_ab`,
     `s^a = σ u^a`, `p = ρ/3`, `σ = 4ρ/(3T)`, and `(s_a k^a)² / T_ab k^a k^b = 4ρ/(3T²) = 2π² g N_s T²/45`. This is
     the source of M1's radiation lemmas.
   * Sec. I B (the discussion of the regimes of (1.10), (1.11), p. 5 of the v4 PDF): for a free massless gas
     (1.11) reduces to "the condition that the temperature gradient, |∇T|, be small" compared with T², and the
     wave-packet estimate (1.13), (1.14) that the scale `s/|∇s|` must exceed the wavelength. This is the source of
     the thermal-scale input.
   * Sec. II D, Eqs. (2.25) to (2.56): the original Bousso bound `S ≤ A/4` from (1.10), (1.11) with no initial
     condition. The final form (2.56) is `S_L ≤ (1/4) A_B^{1/2} (A_B - A_B')^{1/2}`. This is M4. Sec. II D starts by
     replacing s with |s| "without loss of generality" (this is why M4 keeps `0 ≤ s` as a field; see Sec. 3).
     (2.25) chooses λ₀ minimizing f on [0, λ₁] and assumes f continuous; footnote *** extends this by choosing
     `f(λ₀) = (1+ε) glb f`. M4 uses `f(λ₀) ≤ glb f + ε` instead, which also covers glb f = 0 (see M4b).
   * Typo: (2.17) should read `ᾱ = α/(8π)`, not `8πα`. BFM footnote 8 says the barred and unbarred
     quantities should be interchanged. Only `ᾱ = α/(8π)` makes (2.54) give 1/4 under (1.12). M4 checks
     the constants itself.
2. **BFM**: R. Bousso, É. É. Flanagan, D. Marolf, "Simple sufficient conditions for the generalized covariant
   entropy bound", Phys. Rev. D 68, 064001 (2003), doi:10.1103/PhysRevD.68.064001, arXiv:hep-th/0305149. Used:
   * (3.5) gradient assumption `s' ≤ 2π T_ab k^a k^b/ℏ` (one-sided, on one light sheet), (3.6) isolation `s|_B = 0`,
     (3.2) `s = ∓ k^a s_a`.
   * Sec. III A: (3.5) "holds for free Bose and Fermi gases in local thermal equilibrium [FMW]", with an
     order-of-magnitude argument (`∇s ≲ s/Λ`, `s ≲ n/Λ³`, `ρ ≳ nℏ/Λ⁴`). Also: (3.6) can be arranged by changing the
     current "within one or two wavelengths of the initial surface" without violating (3.5).
   * End of Sec. III A: for an absolute entropy current `s^a`, the gradient condition holds on every light sheet
     iff `|k^a k^b ∇_a s_b| ≤ 2π T_ab k^a k^b/ℏ` for all null `k^a` ("the condition cited in the abstract"). This
     two-sided form is what `ThermalScaleAbs` with `c = 2π` matches. (The sentence says "our second condition
     (3.6)" where (3.5) is meant.)
   * Footnote 7: Strominger and Thompson replace (3.6) by `s ≤ -θ/4` on B, "which can be interpreted as demanding
     that the GCEB is satisfied in an infinitesimal neighborhood of B". M3 proves this reading.
   * Sec. II, Eqs. (2.2) to (2.7): the Guedens example. In a closed radiation FRW universe at maximal expansion
     (θ = 0), FMW's (1.10), (1.11) hold, but the GCEB fails for `a_m Δχ ≤ ℏ/(πT)`. The paper says the
     second set of FMW cannot give the GCEB. M3's counterexample is the per-ray version of this.
3. **ST**: A. Strominger, D. Thompson, "A quantum Bousso bound", Phys. Rev. D 70, 044007 (2004),
   doi:10.1103/PhysRevD.70.044007, arXiv:hep-th/0303067. Sec. 5.1, conditions i (`s' ≤ 2π T_ab k^a k^b`) and ii
   (`s(0) ≤ -(1/4) A'(0)`, with the area factor normalized to `A(0) = 1`, so `A'(0) = θ(0)`), and the remark after
   (19): "in order to allow a positive, future-directed entropy flux, the derivative of A must be negative".

No other sources are needed. The Stefan-Boltzmann constant is not used as a theorem. It appears only as a
parameter `a` in `ρ = a T⁴`; see the risks.

## 2. The route in plain words

On one generator, in the adapted frame of `LightSheets` (`ray = (1,1,0,0)`), let the matter be a perfect fluid.
It has energy density ρ, pressure p, temperature T, entropy density σ in its rest frame, and velocity u. Then:

* the null energy is `T(k,k) = (ρ+p) ω²` with `ω = -η(u,k) = u⁰ - u¹`, the frequency of the ray seen by the fluid.
  The pressure term drops because k is null.
* the entropy flux of `s^a = σ u^a` is `s = -s_a k^a = σ ω`.
* local equilibrium gives the Euler relation `ρ + p = Tσ + μn`. We use only `Tσ ≤ ρ + p` (with `T ≥ 0`, `σ ≥ 0`).
  It is an equality for FMW's radiation gas (μ = 0), and it holds whenever `μ n ≥ 0`.
* so `T(k,k) = (ρ+p) ω² ≥ Tσω² = T ω · s ≥ 0`. This needs no unit-velocity condition, since `ω²` is a square.
* one-sided: `s' ≤ c (T ω/ℏ) s` with `c ≤ 2π` gives `s' ≤ (2π/ℏ) T(k,k)`, BFM (3.5).
* two-sided: `|s'| ≤ c (T ω/ℏ) s` with `c ≤ α₂` and `0 ≤ α₂` gives `|s'| ≤ (α₂/ℏ) T(k,k)`, FMW (1.11). With `c = 2π`
  it gives BFM's absolute-current form (end of Sec. III A).
* the hypothesis says: per unit proper length in the fluid frame (`dℓ = ω dλ`), the redshifted entropy density
  `σω` changes by at most a fraction c of itself per thermal length `ℏ/T`. For radiation, `σ ∝ T³`. Then
  `s'/s = 3T'/T + ω'/ω`, which splits into FMW's temperature gradient ("|∇T| small compared with T²") and a
  Doppler term from the fluid's velocity gradients.
* FMW (1.10) for the fluid is `σ ≤ α₁ T/(Għ²)`. For radiation it is exactly `4ρ/(3T²) ≤ α₁/(Għ²)`, FMW's
  footnote. With Stefan-Boltzmann this is a temperature ceiling of Planck order.

For the witness, curvature is built from the fluid's stress with the Kulkarni-Nomizu product `η ⊙ S`. Its
contraction is `2S + tr_η(S) η` for every S (no symmetry needed), so `S = 4πG T` satisfies the per-event Einstein
relation of `Beam.Evolution` with `f = 4πG tr_η T`. Its tidal matrix is `S(k,k)·1`. Its pair symmetries need S
symmetric, which the fluid stress is. Choose a radiation fluid that heats up along the ray (`T = T₀ e^{εx}`) while
it is boosted away (`ω = e^{-2εx}`). Then `T(k,k)` stays constant, so the Jacobi equation has the closed form
`J = (cos x - β sin x)·1`, and the flux `s = s₀ e^{εx}` grows. The first cut has `θ(0) = -2β`. Taking
`β = 2Għ s₀` meets the starting inequality with nonzero flux. Taking `β = 0` gives the Guedens-type failure.
Radiation is traceless (`tr_η T = 3p - ρ = 0`), so `f = 0` and the witness meets `Ric = 8πG T` exactly at each event.

For the starting inequality: under `Evolution`, it holds iff the bound holds on every sheet `[0, L']` with
`0 < L' ≤ L`. This is ST's "infinitesimal neighborhood" reading, proved by comparing right derivatives at 0.
When it fails on a nonexpanding cut, subtracting the constant `s(0)` from the flux leaves `s'` unchanged and
gives a crude bound: the generalized bound holds up to `s(0) ∫₀ᴸ A`, which is at most `s(0) A(0) L` when the
area does not grow. This error grows with the whole sheet length. It is not BFM's sliver argument, which
changes the current only within one or two wavelengths of B. A sliver version needs a ramp, and a ramp raises
`s'` near B, so it needs slack in (3.5) (see the risks and the TODO changes). This plan does not prove it.

**How this differs from the papers.** FMW and BFM argue for the conditions by orders of magnitude. Here
the reduction is exact: an identity for the fluid plus one inequality, the Euler relation. The remaining
input is a single inequality with an explicit constant. When `Tσ = ρ + p` (μn = 0):
the one-sided `ThermalScale` with `c = 2π` is equivalent to BFM (3.5) for that fluid; the two-sided
`ThermalScaleAbs` with `c = α₂` is equivalent to FMW (1.11) for that fluid, and with `c = 2π` to BFM's
absolute-current form; and since `π/4 ≤ 2π`, FMW (1.11) (α₂ = π/4) implies `ThermalScale` with `c = 2π`, so the
input is weaker than FMW (1.11). When `Tσ < ρ + p`, the fluid inputs still imply (3.5) and (1.11), but not
conversely. FMW's gloss leaves out the Doppler term. The split lemma makes it explicit. FMW's footnote ***
(choosing `f(λ₀) = (1+ε) glb f`) does not work when `glb f = 0` and f never vanishes; M4 uses `glb f + ε`.

## 3. Named hypotheses (Prop defs) and their sources

| Name | Statement (on a set `S` of affine parameters) | Source | Strength |
|---|---|---|---|
| `FluidFlux.Equilibrium F S` | `0 < T x`, `0 ≤ σ x`, `T x * σ x ≤ ρ x + p x` | FMW fn §§ (equality, `σ = 4ρ/(3T)`, `p = ρ/3`) | weaker than FMW's gas (≤ instead of =) |
| `FluidFlux.Rate F ds S` | `HasDerivAt F.flux (ds x) x` | BFM (3.5), FMW (1.11) presuppose a differentiable current | regularity only |
| `FluidFlux.ThermalScale F ds c ℏ S` | `ds x ≤ c * T x * ω x / ℏ * F.flux x` (one-sided) | BFM Sec. III A, FMW Sec. I B ("|∇T| small compared with T²", `s/|∇s| ≳ λ`) | c = 2π: with μn = 0 equivalent to BFM (3.5) for the fluid; implied by FMW (1.11) when μn = 0; with μn > 0 strictly stronger than (3.5) |
| `FluidFlux.ThermalScaleAbs F ds c ℏ S` | `|ds x| ≤ c * T x * ω x / ℏ * F.flux x` (two-sided) | BFM end of Sec. III A (absolute current), FMW (1.11) | c = α₂: with μn = 0 equivalent to FMW (1.11) for the fluid; c = 2π: equivalent to BFM's absolute-current form |
| `FluidFlux.FutureUnit F S` | `quad eta (u x) = -1`, `0 < u x 0` (future unit timelike velocity) | definition of a fluid velocity | kinematics; used only where `ω > 0` is needed |
| (M1 parameter, not a Prop) `σ x ≤ α₁ T x/(Għ²)` | FMW (1.10) for the fluid | FMW fn §§ | equivalent to (1.10) when μn = 0 |
| (M4) `LocalBousso.Local B G ℏ L α₁ α₂` | geometry fields of `Evolution`, `θ(0) ≤ 0`, `0 ≤ s`, (1.10), (1.11), (1.12) with `≤ 1` | FMW (1.10) to (1.12), Sec. II D | as FMW, with (1.12) relaxed from = to ≤, plus the extra field `0 ≤ s` (below) |

The field `nonneg : 0 ≤ s` of `Local` is an input beyond FMW. FMW drop it by replacing s with |s| (Sec. II D,
"without loss of generality"), using `||s|'| ≤ |s'|`. In Lean `|s|` need not be differentiable where s changes
sign, so `rate` and `slope` would not transfer. For fluids it costs nothing: `flux_nonneg` gives it from
`FutureUnit` and `Equilibrium`.

No new axioms. No hypothesis is used by a theorem that does not need it. Each theorem below lists only
what its proof uses.

## 4. Milestones

Work as drafts in `lean/drafts/entropy-flow/`. Save finished files with `leanc.sh --olean` and import
them. Batch fixes between compiles. Install each file into `lean/FromAxioms/` when it compiles.

**Namespacing.** `map/tools/leanindex.py` keys a declaration as `Module:name` with the prefix
`FromAxioms.<Module>.` removed. So every new declaration lives in its own file's namespace
(`FromAxioms.FluidFlux`, `FromAxioms.FluidBeam`, `FromAxioms.InitialCut`, `FromAxioms.LocalBoussoComparison`,
`FromAxioms.LocalBousso`), as `Bekenstein.Slab` does. No declaration is added to `FromAxioms.LightSheets.Beam...`
from a new file. Statements about `Beam.Evolution` are written with explicit arguments (`Evolution.mono H`,
`Geometry B G L`, `Local B G ℏ L α₁ α₂`), not with dot notation on `B` or `H`.

### M1. `FromAxioms/FluidFlux.lean` (about 3 h). Imports `FromAxioms.LightSheets`.

Reuses `Horizon.eta`, `Horizon.quad`, `Horizon.quad_vec`, `LightSheets.ray`, `LightSheets.null_ray`,
`LightSheets.Form`, `LightSheets.Beam` (`energy`, `s`, `ds`), Mathlib `HasDerivAt.congr_of_eventuallyEq`,
`IsOpen.mem_nhds`.

```lean
namespace FromAxioms.FluidFlux
open FromAxioms.Horizon FromAxioms.LightSheets Set Real

def lower (u : Fin 4 → ℝ) : Fin 4 → ℝ := eta *ᵥ u
/-- (ρ+p) u_a u_b + p η_ab -/
def fluid (ρ p : ℝ) (u : Fin 4 → ℝ) : Form := (ρ + p) • Matrix.vecMulVec (lower u) (lower u) + p • eta
/-- ω = -η(u,k): the ray's frequency seen by the fluid. -/
def freq (u : Fin 4 → ℝ) : ℝ := -(lower u ⬝ᵥ ray)

theorem freq_eq (u) : freq u = u 0 - u 1
theorem fluid_symm (ρ p u) : (fluid ρ p u).IsSymm
theorem fluid_energy (ρ p u) : quad (fluid ρ p u) ray = (ρ + p) * freq u ^ 2      -- uses null_ray
theorem freq_pos {u} (hu : quad eta u = -1) (h0 : 0 < u 0) : 0 < freq u

structure Profile where
  ρ : ℝ → ℝ
  p : ℝ → ℝ
  T : ℝ → ℝ
  σ : ℝ → ℝ
  u : ℝ → Fin 4 → ℝ
def Profile.stress (F : Profile) (x : ℝ) : Form := fluid (F.ρ x) (F.p x) (F.u x)
def Profile.ω (F : Profile) (x : ℝ) : ℝ := freq (F.u x)
/-- s = -s_a k^a for s^a = σ u^a -/
def Profile.flux (F : Profile) (x : ℝ) : ℝ := F.σ x * F.ω x

def FutureUnit (F : Profile) (S : Set ℝ) : Prop := ∀ x ∈ S, quad eta (F.u x) = -1 ∧ 0 < F.u x 0
def Equilibrium (F : Profile) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, 0 < F.T x ∧ 0 ≤ F.σ x ∧ F.T x * F.σ x ≤ F.ρ x + F.p x
def Rate (F : Profile) (ds : ℝ → ℝ) (S : Set ℝ) : Prop := ∀ x ∈ S, HasDerivAt F.flux (ds x) x
/-- One-sided: the form of BFM (3.5) on one light sheet. -/
def ThermalScale (F : Profile) (ds : ℝ → ℝ) (c ℏ : ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ds x ≤ c * F.T x * F.ω x / ℏ * F.flux x
/-- Two-sided: the form of FMW (1.11) and of BFM's absolute-current condition. -/
def ThermalScaleAbs (F : Profile) (ds : ℝ → ℝ) (c ℏ : ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, |ds x| ≤ c * F.T x * F.ω x / ℏ * F.flux x

theorem ThermalScaleAbs.upper (h : ThermalScaleAbs F ds c ℏ S) : ThermalScale F ds c ℏ S   -- le_abs_self
theorem flux_nonneg (hU : FutureUnit F S) (hE : Equilibrium F S) : ∀ x ∈ S, 0 ≤ F.flux x
/-- T ω s = T σ ω² ≥ 0. -/
theorem scale_nonneg (hE : Equilibrium F S) : ∀ x ∈ S, 0 ≤ F.T x * F.ω x * F.flux x
/-- T(k,k) ≥ T ω s. -/
theorem energy_ge (hE : Equilibrium F S) :
    ∀ x ∈ S, F.T x * F.ω x * F.flux x ≤ quad (F.stress x) ray
/-- BFM (3.5) for the fluid. -/
theorem gradient_of_scale (hh : 0 < ℏ) (hc : c ≤ 2 * π) (hE : Equilibrium F S)
    (hS : ThermalScale F ds c ℏ S) : ∀ x ∈ S, ds x ≤ 2 * π / ℏ * quad (F.stress x) ray
/-- FMW (1.11) for the fluid. -/
theorem fmw_slope (hh : 0 < ℏ) (hα : 0 ≤ α₂) (hc : c ≤ α₂) (hE : Equilibrium F S)
    (hS : ThermalScaleAbs F ds c ℏ S) : ∀ x ∈ S, |ds x| ≤ α₂ / ℏ * quad (F.stress x) ray
/-- FMW (1.10) for the fluid. -/
theorem fmw_square (hG : 0 < G) (hh : 0 < ℏ) (hα : 0 ≤ α₁) (hE : Equilibrium F S)
    (hσ : ∀ x ∈ S, F.σ x ≤ α₁ * F.T x / (G * ℏ ^ 2)) :
    ∀ x ∈ S, F.flux x ^ 2 ≤ α₁ / (G * ℏ ^ 2) * quad (F.stress x) ray
/-- FMW footnote §§: for radiation the ratio is 4ρ/(3T²). -/
theorem radiation_ratio {ρ T : ℝ} (u) (hρ : ρ ≠ 0) (hT : T ≠ 0) (hω : freq u ≠ 0) :
    (4 * ρ / (3 * T) * freq u) ^ 2 / quad (fluid ρ (ρ / 3) u) ray = 4 * ρ / (3 * T ^ 2)
/-- Radiation: the thermal scale splits into a temperature term and a Doppler term.
S must be open: `Rate` is a neighbourhood statement, and hρ, hσ hold only on S. -/
theorem radiation_scale {a c ℏ : ℝ} (hSo : IsOpen S) (ha : 0 < a) (hh : 0 < ℏ)
    (hρ : ∀ x ∈ S, F.ρ x = a * F.T x ^ 4) (hσ : ∀ x ∈ S, F.σ x = 4 * F.ρ x / (3 * F.T x))
    (hT : ∀ x ∈ S, HasDerivAt F.T (dT x) x) (hω : ∀ x ∈ S, HasDerivAt F.ω (dω x) x)
    (hU : FutureUnit F S) (hpos : ∀ x ∈ S, 0 < F.T x)
    (h : ∀ x ∈ S, 3 * |dT x| / F.T x + |dω x| / F.ω x ≤ c * F.T x * F.ω x / ℏ) :
    let ds := fun x => 4 * a / 3 * (3 * F.T x ^ 2 * dT x * F.ω x + F.T x ^ 3 * dω x)
    Rate F ds S ∧ ThermalScaleAbs F ds c ℏ S
/-- Hand the fluid to a beam: the gradient field of `Beam.Evolution`. -/
theorem beam_gradient (B : Beam) (hT : ∀ x ∈ Ioo 0 L, B.T x = F.stress x) (hds : ∀ x ∈ Ioo 0 L, B.ds x = ds x)
    (hh : 0 < ℏ) (hc : c ≤ 2 * π) (hE : Equilibrium F (Ioo 0 L)) (hS : ThermalScale F ds c ℏ (Ioo 0 L)) :
    ∀ x ∈ Ioo 0 L, B.ds x ≤ 2 * π / ℏ * B.energy x
```
`radiation_scale` proof: on the open set S, `F.flux =ᶠ[𝓝 x] fun y => 4 * a / 3 * F.T y ^ 3 * F.ω y`
(`IsOpen.mem_nhds`), so `HasDerivAt.congr_of_eventuallyEq` gives `Rate`. Then
`|ds| ≤ (4a/3) T³ ω (3|T'|/T + |ω'|/ω) = flux · (3|T'|/T + |ω'|/ω)`, using `ω > 0` from `FutureUnit` and `freq_pos`.

Witness in M1: `restRadiation T₀ ρ₀` is the uniform radiation fluid at rest (`u = ![1,0,0,0]`, `ds = 0`). For
`0 < T₀`, `0 < ρ₀`, `0 < ℏ`, `0 ≤ c` it meets `FutureUnit`, `Equilibrium`, `Rate _ 0 univ` and
`ThermalScaleAbs _ 0 c ℏ univ`. M2 gives the real witness. Optional:
`fluid_at_rest : fluid ρ p ![1,0,0,0] = Matrix.of (Forces.fluidStress ρ p)` ties this to `Forces.fluidStress`, but
only if importing `Forces` is cheap. Otherwise state it in M2's header comment.

### M2. `FromAxioms/FluidBeam.lean` (about 4 h). Imports `FluidFlux`, `Bekenstein`.

Reuses `LightSheets.RiemannSymmetries`, `contraction`, `tidal`, `screen_trace`, `null_einstein`,
`Beam.Evolution`, `Beam.Conditions`, `Bekenstein.quad_smul`, `Bekenstein.shear_scalar`, the proof pattern of
`Bekenstein.model_evolution` and `model_entropy_pos`, `Raychaudhuri.hasDerivAt_matrix_iff` (a project lemma,
`Raychaudhuri.lean:82`, not Mathlib), `Raychaudhuri.expansion`/`deformation`, and Mathlib
`Real.cos_pos_of_mem_Ioo`, `Real.one_sub_sq_div_two_le_cos`, `Real.sin_le`. (`Evolution.of_empty_cut` is not used:
the flux is nonzero.)

```lean
namespace FromAxioms.FluidBeam
/-- η ⊙ S (Kulkarni-Nomizu). -/
def kn (S : Form) : Tensor := fun a b c e =>
  eta a c * S b e + eta b e * S a c - eta a e * S b c - eta b c * S a e
def traceEta (S : Form) : ℝ := -S 0 0 + S 1 1 + S 2 2 + S 3 3
theorem kn_symmetries (hS : S.IsSymm) : RiemannSymmetries (kn S)
theorem kn_contraction (S : Form) : contraction (kn S) = (2 : ℝ) • S + traceEta S • eta
theorem kn_tidal (S : Form) : tidal (kn S) = quad S ray • (1 : Screen)
/-- Any stress (symmetric or not) meets the per-event Einstein relation of `Evolution`. -/
theorem kn_einstein (T : Form) (G : ℝ) :
    contraction (kn ((4 * π * G) • T)) - (8 * π * G) • T = (4 * π * G * traceEta T) • eta
theorem radiation_traceless (ρ u) (hu : quad eta u = -1) : traceEta (FluidFlux.fluid ρ (ρ / 3) u) = 0

/-- Radiation heating along the ray while boosted away: T = T₀ e^{εx}, rapidity 2εx,
ρ = ρ₀ e^{4εx} with ρ₀ = 3/(16πG), so T(k,k) = 1/(4πG) and the tidal matrix is 1. -/
noncomputable def heatingProfile (G T₀ ε : ℝ) : FluidFlux.Profile
noncomputable def fluidBeam (G ℏ T₀ ε β : ℝ) : Beam   -- J = (cos x - β sin x)•1, V = (-sin x - β cos x)•1,
                                                     -- R = kn (4πG • stress), T = stress, s = flux, ds = ε * flux
theorem fluidBeam_energy : (fluidBeam G ℏ T₀ ε β).energy x = 1 / (4 * π * G)
theorem fluidBeam_flux : (fluidBeam G ℏ T₀ ε β).s x = Real.exp (ε * x) / (4 * π * G * T₀)
theorem fluidBeam_theta0 : expansion (fluidBeam G ℏ T₀ ε β).J (fluidBeam G ℏ T₀ ε β).V 0 = -2 * β
/-- Radiation is traceless, so the witness meets Ric = 8πG T exactly (f = 0). -/
theorem fluidBeam_einstein_exact (hG : 0 < G) :
    contraction ((fluidBeam G ℏ T₀ ε β).R x) = (8 * π * G) • (fluidBeam G ℏ T₀ ε β).T x

/-- **Witness.** A radiation fluid in local equilibrium with nonzero flux on the first cut meets every
field of `Beam.Conditions`. The gradient field comes from `FluidFlux.gradient_of_scale`. -/
theorem fluid_conditions (hG : 0 < G) (hh : 0 < ℏ) (hT₀ : 0 < T₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : 15 * ε ≤ 2 * π * T₀ / ℏ) (hL0 : 0 ≤ L) (hL : L ≤ 1 / (1 + ℏ / (2 * π * T₀))) :
    let B := fluidBeam G ℏ T₀ ε (ℏ / (2 * π * T₀))
    B.Conditions G ℏ L ∧ FluidFlux.FutureUnit (heatingProfile G T₀ ε) (Icc 0 L) ∧
      FluidFlux.Equilibrium (heatingProfile G T₀ ε) (Icc 0 L) ∧
      FluidFlux.Rate (heatingProfile G T₀ ε) B.ds (Ioo 0 L) ∧
      FluidFlux.ThermalScaleAbs (heatingProfile G T₀ ε) B.ds (2 * π) ℏ (Ioo 0 L) ∧ 0 < B.s 0
theorem fluid_entropy_pos (...) (hL0 : 0 < L) : 0 < (fluidBeam G ℏ T₀ ε (ℏ / (2 * π * T₀))).entropy L
theorem fluid_witness_exists (hG hh) : ∃ T₀ ε L, 0 < ε ∧ 0 < L ∧ (all of the above)   -- ε = min 1 (2πT₀/(15ℏ))
```
Arithmetic: `s(0) = 1/(4πG T₀)`, `θ(0) = -2β`, and `β = ℏ/(2πT₀)` gives `-θ(0)/(4Għ) = s(0)`, so the starting inequality
holds with equality. Regularity: for `0 ≤ x < 1/(1+β) ≤ 1`, `cos x - β sin x ≥ 1 - x/2 - βx > 0`. Thermal scale via
`radiation_scale` on the open set `Ioo 0 L`: `3|T'|/T + |ω'|/ω = 5ε`, and the right side is `c T₀ e^{-εx}/ℏ`, so the
condition is `5ε e^{εx} ≤ 2πT₀/ℏ`, which holds since `e^{εx} ≤ e < 3` and `15ε ≤ 2πT₀/ℏ`. `ThermalScaleAbs.upper`
then feeds `gradient_of_scale`.

### M3. `FromAxioms/InitialCut.lean` (about 3 to 4 h). Imports `FluidBeam`.

Reuses `Beam.Evolution`, `Evolution.of_empty_cut`, `Conditions.bound`, `Conditions.area_continuous` (its proof
uses only `deviation`, so M3 restates it for `Evolution`), `Raychaudhuri.area_rate`,
`Raychaudhuri.continuousAt_of_hasDerivAt`, Mathlib `intervalIntegral.integral_hasDerivWithinAt_right`,
`hasDerivWithinAt_iff_tendsto_slope`, `le_of_tendsto_of_tendsto`.

```lean
namespace FromAxioms.InitialCut
open FromAxioms.LightSheets FromAxioms.LightSheets.Beam

theorem Evolution.mono (H : B.Evolution G ℏ L) (h0 : 0 ≤ L') (h : L' ≤ L) : B.Evolution G ℏ L'
theorem Evolution.area_continuous (H : B.Evolution G ℏ L) : ContinuousOn B.area (Icc 0 L)
/-- A crude bound without isolation: subtract the constant s(0) from the flux (s' is unchanged).
The error term grows with the whole sheet length; it is not BFM's sliver argument. -/
theorem Evolution.bound_with_inflow (H : B.Evolution G ℏ L) (hG : 0 < G) (hh : 0 < ℏ)
    (inward : expansion B.J B.V 0 ≤ 0) :
    B.entropy L ≤ (B.area 0 - B.area L) / (4 * (G * ℏ)) + B.s 0 * ∫ x in 0..L, B.area x
/-- The same with the error at most s(0) A(0) L, when the area does not grow. -/
theorem Evolution.bound_with_inflow_le (H : B.Evolution G ℏ L) (hG : 0 < G) (hh : 0 < ℏ)
    (inward : expansion B.J B.V 0 ≤ 0) (hs0 : 0 ≤ B.s 0) (hA : ∀ x ∈ Icc 0 L, B.area x ≤ B.area 0) :
    B.entropy L ≤ (B.area 0 - B.area L) / (4 * (G * ℏ)) + B.s 0 * B.area 0 * L
/-- ST condition ii is necessary (BFM footnote 7's reading). -/
theorem initial_of_short_bounds (H : B.Evolution G ℏ L) (hL : 0 < L) (hG : 0 < G) (hh : 0 < ℏ)
    (hb : ∀ᶠ t in 𝓝[>] 0, B.entropy t ≤ (B.area 0 - B.area t) / (4 * (G * ℏ))) :
    B.s 0 ≤ -expansion B.J B.V 0 / (4 * (G * ℏ))
/-- The starting inequality is exactly the bound on every short sheet. -/
theorem initial_iff (H : B.Evolution G ℏ L) (hL : 0 < L) (hG : 0 < G) (hh : 0 < ℏ) :
    B.s 0 ≤ -expansion B.J B.V 0 / (4 * (G * ℏ)) ↔
      ∀ t ∈ Ioc 0 L, B.entropy t ≤ (B.area 0 - B.area t) / (4 * (G * ℏ))
/-- Guedens-type failure (BFM Sec. II): zero expansion, positive radiation flux. The fluid meets
`Evolution`, FMW (1.10) and (1.11), and the fluid inputs, yet some short sheet violates the bound. -/
theorem guedens (hG : 0 < G) (hh : 0 < ℏ) (hT₀ : 0 < T₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hα₂0 : 0 ≤ α₂) (hα₂ : α₂ ≤ 2 * π) (hε : 15 * ε ≤ α₂ * T₀ / ℏ)
    (hα₁ : 0 ≤ α₁) (hT₀big : ℏ ^ 2 * Real.exp 2 ≤ 4 * π * α₁ * T₀ ^ 2) (hL0 : 0 < L) (hL : L ≤ 1 / 2) :
    let B := FluidBeam.fluidBeam G ℏ T₀ ε 0
    B.Evolution G ℏ L ∧ (∀ x ∈ Icc 0 L, B.s x ^ 2 ≤ α₁ / (G * ℏ ^ 2) * B.energy x) ∧
      (∀ x ∈ Ioo 0 L, |B.ds x| ≤ α₂ / ℏ * B.energy x) ∧
      ∃ t ∈ Ioc 0 L, (B.area 0 - B.area t) / (4 * (G * ℏ)) < B.entropy t
```
Proofs: `bound_with_inflow` applies `of_empty_cut` and `Conditions.bound` to `{B with s := fun x => B.s x - B.s 0}`.
Its `Evolution` is `H` field by field, since `ds` is unchanged. Then split the integral (`s·A` and `A` are
continuous on `Icc` by `flow` and `Evolution.area_continuous`). `bound_with_inflow_le` bounds `∫ A ≤ A(0) L`
by `intervalIntegral.integral_mono_on`. `initial_of_short_bounds`: both sides vanish at 0. Their right
derivatives are `s(0) A(0)` (FTC; `s·A` is continuous) and `-θ(0)A(0)/(4Għ)` (`area_rate` at 0, from
`deviation 0` and `regular 0`). Compare the slopes and divide by `A(0) > 0`. `initial_iff` (⇒) uses
`Evolution.mono` and `Conditions.bound` on `[0, t]`. `guedens` is `initial_iff` plus `θ(0) = 0 < 4Għ s(0)`.
(1.10) and (1.11) come from M1's `fmw_square` and `fmw_slope` (with `hα₂0`) with `σ = 4ρ/(3T)`.
`4ρ/(3T²) = e^{2εx}/(4πG T₀²)` is at most `α₁/(Għ²)` by `hT₀big`, since `e^{2εx} ≤ e²`.

Reading for the box: with nonzero flux on the first cut, the starting inequality says the cut contracts at
least as fast as `4Għ s(0)`. For a fluid, `s(0) = σω`. It is a condition on the cut, and no property of the
matter gives it. The Guedens model has the fluid inputs and fails it.

### M4 (optional, published: FMW Sec. II D). The original bound with no starting inequality

Without it, the box stays as M1 to M3 leave it. With it, a sub-Planckian fluid in local equilibrium obeys
`S ≤ A/(4Għ)` on every light sheet, with no isolation or starting inequality. This is the case the TODO asks
about ("cuts with nonzero flux"), for the original bound. Budget: 15 to 20 h in three files.

**M4a. `FromAxioms/LocalBoussoComparison.lean` (about 6 h).** Imports `InitialCut`.
```lean
namespace FromAxioms.LocalBoussoComparison
/-- The geometric fields of `Evolution` without flux conditions. -/
structure Geometry (B : Beam) (G L : ℝ) : Prop      -- length, riemann, einstein, deviation, regular, twistFree
theorem Evolution.geometry (H : B.Evolution G ℏ L) : Geometry B G L
theorem Geometry.theta_deriv (H : Geometry B G L) ...  -- general θ(0): as Bekenstein.Slab.theta_deriv
theorem Geometry.nonexpanding (H : Geometry B G L) (start : Bekenstein.theta B 0 ≤ 0)
    (hf : ∀ x ∈ Ioo 0 L, 0 ≤ Bekenstein.focusingTerm B G x) : ∀ x ∈ Ico 0 L, Bekenstein.theta B x ≤ 0
theorem Geometry.area_antitone (...) : AntitoneOn B.area (Icc 0 L)      -- with continuity at L
/-- G = √(A/A₀): G' = θG/2, G'' = -(f/2) G on [0, L). -/
theorem Geometry.root_deriv, Geometry.root_second
/-- Sturm comparison against cos (no Mathlib lemma; proved with W = g' cos(cx) + c g sin(cx),
whose derivative is (g'' + c² g) cos(cx) ≤ 0 on [0, t] when c t ≤ π/2). -/
theorem sturm_cos {g g' g'' : ℝ → ℝ} {c t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t) (ht : c * t ≤ π / 2) ...
    (h : ∀ x ∈ Ioo 0 t, g'' x ≤ -c ^ 2 * g x) (hpos : ∀ x ∈ Icc 0 t, 0 ≤ g x)
    (h0 : g 0 = 1) (h0' : g' 0 ≤ 0) : g t ≤ Real.cos (c * t)
```
Uses `Bekenstein.theta`, `Bekenstein.focusingTerm`, `Bekenstein.Slab.theta_deriv`, `Bekenstein.Slab.nonexpanding`
(proof pattern), Mathlib `antitoneOn_of_deriv_nonpos`, `Real.mul_le_sin`, `Real.cos_pos_of_mem_Ioo`.

**M4b. `FromAxioms/LocalBoussoFocus.lean` (about 5 h).** Imports `LocalBoussoComparison`.
FMW (2.26) with the infimum `f₀ = sInf (f '' Icc 0 t₁)` (no continuity of T needed), plus the steps FMW's
footnote *** leaves implicit.
```lean
namespace FromAxioms.LocalBoussoFocus
/-- FMW (2.26). Cases: f₀ = 0 (trivial, the right side is ≥ 0 by area_antitone); f₀ > 0 with
c = √(f₀/2) and c t₁ > π/2 (impossible: sturm_cos at t' = π/(2c) < t₁ < L gives √(A t'/A 0) ≤ 0,
against `regular`); f₀ > 0 and c t₁ ≤ π/2 (sturm_cos at t₁, then cos² χ ≤ 1 - (2χ/π)² from Real.mul_le_sin,
and A L ≤ A t₁). -/
theorem inf_focus_le (H : Geometry B G L) (start : Bekenstein.theta B 0 ≤ 0)
    (hf : ∀ x ∈ Ioo 0 L, 0 ≤ Bekenstein.focusingTerm B G x) (ht : t₁ ∈ Ioo 0 L) :
    sInf (focus '' Icc 0 t₁) ≤ π ^ 2 * (1 - B.area L / B.area 0) / (2 * t₁ ^ 2)
/-- The point FMW (2.39)-(2.41) need: for each ε > 0 a λ₀ ∈ [0, t₁] with f(λ₀) ≤ f₀ + ε
(Real.lt_sInf_add_pos). Additive, not (1+ε) f₀, since f₀ may be 0. -/
theorem exists_near_inf (ht : 0 ≤ t₁) (hbdd : BddBelow (focus '' Icc 0 t₁)) (hε : 0 < ε) :
    ∃ λ₀ ∈ Icc 0 t₁, focus λ₀ ≤ sInf (focus '' Icc 0 t₁) + ε
/-- FMW (2.45) by the mean value theorem (`exists_hasDerivAt_eq_slope`). -/
theorem log_root_slope (...) : -(G' x / G x) ≤ (1 - B.area L / B.area 0) / (L - x)
```
Here `focus x = 8πG energy x + tr(shear²)` at interior points; at the end point 0 the infimum is taken over
`Icc 0 t₁` with the value of `focusingTerm` at 0, which is defined since `deviation 0` holds.

**M4c. `FromAxioms/LocalBousso.lean` (about 7 h).** Imports `LocalBoussoFocus`.
```lean
namespace FromAxioms.LocalBousso
structure Local (B : Beam) (G ℏ L α₁ α₂ : ℝ) : Prop extends LocalBoussoComparison.Geometry B G L where
  flow : ContinuousOn B.s (Icc 0 L)
  rate : ∀ x ∈ Ioo 0 L, HasDerivAt B.s (B.ds x) x
  start : expansion B.J B.V 0 ≤ 0
  nonneg : ∀ x ∈ Icc 0 L, 0 ≤ B.s x          -- extra input beyond FMW, see Sec. 3
  square : ∀ x ∈ Icc 0 L, B.s x ^ 2 ≤ α₁ / (G * ℏ ^ 2) * B.energy x       -- FMW (1.10)
  slope : ∀ x ∈ Ioo 0 L, |B.ds x| ≤ α₂ / ℏ * B.energy x                   -- FMW (1.11)
  constants : 0 < α₁ ∧ 0 < α₂ ∧ (π * α₁) ^ (1 / 4 : ℝ) + (α₂ / π) ^ (1 / 2 : ℝ) ≤ 1   -- FMW (1.12)
/-- FMW (2.56). -/
theorem Local.bound (H : Local B G ℏ L α₁ α₂) (hG : 0 < G) (hh : 0 < ℏ) :
    B.entropy L ≤ Real.sqrt (B.area 0) * Real.sqrt (B.area 0 - B.area L) / (4 * (G * ℏ))
/-- FMW (1.5), Bousso's original bound, on one generator. -/
theorem Local.original (H : Local B G ℏ L α₁ α₂) (hG hh) : B.entropy L ≤ B.area 0 / (4 * (G * ℏ))
theorem local_light_sheet_bound (μ) (B : X → Beam) (length) ... : ∫ entropy ≤ (∫ area 0) / (4 * (G * ℏ))
/-- Fluids: FutureUnit, Equilibrium, Rate, ThermalScaleAbs c with c ≤ α₂, and σ ≤ α₁T/(Għ²) give `Local`. -/
theorem local_of_fluid (...) : Local B G ℏ L α₁ α₂
/-- Witness, and the contrast FMW v4 notes: the Guedens beam of M3 meets `Local` (α₁ = 1/(16π),
α₂ = π/4) and obeys the original bound, while the generalized bound fails on it. -/
theorem guedens_local (...) : Local (FluidBeam.fluidBeam G ℏ T₀ ε 0) G ℏ L (1 / (16 * π)) (π / 4) ∧ ...
```
Proof plan: prove the bound at every cut `t < L`, where everything is regular. Then pass to `L` by continuity,
as `Conditions.bound` does (astigmatic caustics can make `G'` blow up at `L`). Inside, for fixed `t₁` and
`ε > 0`: pick `λ₀` by `exists_near_inf`; FMW's boundary term (2.39), (2.40) uses `s(λ₀)² ≤ ᾱ₁ f(λ₀) ≤ ᾱ₁(f₀ + ε)`
(from `square`, `ᾱ = α/(8π)`, and `8πG energy ≤ focus`), and `inf_focus_le` bounds `f₀`, giving (2.41) with
`+ ε` under the square root. Get each integral inequality of FMW (2.31) to (2.52) from the sign of the
derivative of an explicit auxiliary function (`antitoneOn_of_deriv_nonpos`, as in `Bekenstein.Slab.loss_before`).
This never integrates `ds` or `f`, so no integrability hypotheses are added. Then send `ε → 0`
(`le_of_forall_pos_le_add` on the final inequality, with `Real.sqrt` continuous). Take the cut `t₁ = τ t` with
`τ = √a/(√a+√b)`. Then `a/τ + b/(1-τ) = (√a+√b)²`, and with `ᾱ = α/(8π)` this is `≤ 1/4` under (1.12). There are
two limits to `L` (the cut `t` and, through `t₁ = τ t`, the comparison point) and the ε-limit; do the ε-limit first,
at fixed `t`.

## 5. Risks

* **Scope of the derivation.** `ThermalScale` remains an input. With μn = 0 and c = 2π it is algebraically BFM
  (3.5) for the fluid. The gain is that the input is now about measurable profiles (T, σ, ω) with an explicit
  constant, and that it is implied by FMW (1.11) for the fluid when μn = 0. Deriving it from kinetic theory
  (Chapman-Enskog) or from a QFT thermal state would be new work, and no paper does it. It stays as the residual TODO.
* **Euler relation.** `Tσ ≤ ρ + p` fails when `μ n < 0`. Then use the fluid form of (3.5) directly, with the thermal
  scale stated against `(ρ+p)ω/T` in place of `σω`. Say this in the box. Only FMW's footnote (μ = 0) is cited.
  No textbook citation for μ ≠ 0 was verified, so none is used.
* **Per-ray model, not a spacetime.** Like `Bekenstein.modelBeam`, the witness satisfies the per-event Einstein
  relation in a moving adapted frame (exactly `Ric = 8πG T`, since radiation is traceless). It does not satisfy
  the Bianchi identity or a global metric. State this in the docstring, as `model_slab` does. The Doppler term
  `ω'/ω` equals the fluid's acceleration, shear and expansion along the ray. Lean keeps ω as a profile and does
  not prove this relation, which would need 4D fluid kinematics.
* **BFM's sliver step is not proved.** `bound_with_inflow` subtracts a constant, which is the only change that
  keeps `s'` the same; its error grows with the sheet length. A version confined to a thermal wavelength must ramp
  the flux up from 0, which raises `s'` near B by about `s(0)/w` over a ramp of width `w`. That fits under (3.5) only
  if (3.5) holds with slack, `s' ≤ 2π T_kk/ℏ - δ`, and then `w ≥ s(0)/δ`. With `HasDerivAt` everywhere the ramp
  must be smooth (no `min` or kink). This is a separate item, not part of this plan.
* **Stefan-Boltzmann.** Mathlib has `riemannZeta_four` but not `∫₀^∞ x³/(eˣ-1) dx = π⁴/15`. So `ρ = aT⁴` takes `a`
  as a parameter, and the Planck-order ceiling `T² ≤ 45 α₁ ℏ/(2π² g G)` is a remark, not a theorem.
* **M4 cost.** 15 to 20 h: Sturm comparison, the three cases of `inf_focus_le`, the ε-limit, two limits to `L`,
  and the FMW bookkeeping. The auxiliary-function approach avoids integrability side goals, but the constant
  algebra with rpow `(·)^{1/4}` needs care. Prove FMW's constant with `Real.sqrt` twice instead of rpow if that
  is simpler (`(πα₁)^{1/4} = √(√(πα₁))`).
* **`fluidBeam` arithmetic.** The constants (`ρ₀ = 3/(16πG)`, `β = ℏ/(2πT₀)`, `e < 3`) make many `field_simp`
  goals. Isolate them in small lemmas (`fluidBeam_energy`, `fluidBeam_flux`, `fluidBeam_theta0`) and compile them first.
* **Relation to untracked modules.** `DerivativeExpansion` (geometric-series error for a gradient expansion,
  small parameter q) has the same spirit as `ThermalScale`, a small gradient parameter `ℏ|∇|/T`. It is not
  used, and nothing is duplicated. `Landauer` and `ModeCount` are unrelated. `Thermal.first_law` (dE = T dS)
  is not enough for the Euler relation, which needs extensivity. It is not used.

## 6. Map and TODO changes when done

**`given-entropy-flux-bounds`** (`data-4.js:84`): keep `k: 'as'` (the thermal scale is still assumed). New `x`, roughly:
"For a perfect fluid in local equilibrium the flux is σω and the null energy is at least Tω times it, so the
gradient condition follows from one input: the redshifted entropy density rises by at most 2π times itself
per thermal length ℏ/T (FMW's 'gradient small compared with T²', with the Doppler term). FMW's two pointwise
conditions follow the same way from the two-sided form. The starting inequality is the bound on arbitrarily
short sheets; with nonzero flux it requires a contracting cut. Lean gives a radiation fluid, heating and
receding along the ray, that meets all the conditions with positive flux on the first cut, and a Guedens-type
fluid that meets FMW's conditions but not the generalized bound."
Add `src`: `"flanagan2000#Sec. I B and footnote §§"`, `"bousso2003b#Sec. II, Sec. III A and footnote 7"`.
Add `lean` (keys as `leanindex.py` makes them, `Module:name` without the `FromAxioms.<Module>.` prefix):
`'FluidFlux:gradient_of_scale'`, `'FluidFlux:fmw_square'`, `'FluidFlux:fmw_slope'`, `'FluidFlux:radiation_scale'`,
`'FluidBeam:fluid_conditions'`, `'InitialCut:initial_iff'`, `'InitialCut:Evolution.bound_with_inflow'`,
`'InitialCut:guedens'`. Keep `'LightSheets:Beam.Conditions'` and `'Bekenstein:model_slab'`.
**`light-sheet-entropy-bound`**: no change from M1 to M3. After M4, either add `'LocalBousso:Local.original'` and
`'LocalBousso:local_light_sheet_bound'` with `"flanagan2000#Sec. II D"`, or add a new `pr` box
`local-bousso` ("Bousso's bound from pointwise conditions") with `d: ['null-screen-ricci-trace', 'null-geodesic-focusing', 'einstein-equation-from-action', 'given-entropy-flux-bounds']`.
Regenerate `map/tools/decls.json` and the Lean section as the project's tools do, and check that every new ref resolves.

**TODO.md** (items named by text; HEAD line numbers in parentheses):
* "Light sheets and the gravity argument", item "`given-entropy-flux-bounds`. Give a matter model ..." (375 to 377):
  replace with the residual: "`given-entropy-flux-bounds`. For a fluid the conditions reduce to `FluidFlux.ThermalScale`
  and `Equilibrium`. Derive the thermal scale from kinetic theory or a thermal state, and relate `ω'` to the
  fluid's acceleration, shear and expansion."
* Priority item 7, "`given-entropy-flux-bounds` (7), in part" (129): say the fluid case is proved up to the thermal-scale
  input, and the starting inequality is characterized (`InitialCut.initial_iff`).
* Audit B11-2, "`given-entropy-flux-bounds`, `given-opposing-light-sheets`, `given-light-sheet-record-crossing`: no witness exists ..." (761 to 764): the
  `Beam.Conditions` and `Bekenstein.Slab` parts are already met by `Bekenstein.model_slab`; `FluidBeam.fluid_conditions`
  adds a witness with nonzero initial flux. Reduce the item to `given-light-sheet-record-crossing` (`AreaCapacity.Crossing`) only.
* H section, **Light sheets** (848): "Derive the entropy gradient in `given-entropy-flux-bounds`" becomes "derive the
  thermal scale in `given-entropy-flux-bounds`".
* Add an item for BFM's sliver step (a smooth ramp under a gradient condition with slack, see the risks), and
  M4 as its own item if it is deferred. Save this plan in `lean/drafts/plans/entropy-flow.md`, list it in TODO,
  and drop fixed items rather than keeping a fixed list.

## 7. Skeptic points not adopted

* **FMW page numbers.** The skeptic said footnote §§ and the Sec. I B discussion are on p. 4 of the arXiv v4 PDF,
  not p. 5. I extracted the v4 PDF (`arxiv.org/pdf/hep-th/9908070v4`) page by page with `pdftotext -f N -l N`.
  The text "the condition that the temperature gradient, |∇T|, be small", the marker "the Planck temperature §§"
  and the footnote body ("for a free massless boson gas ... σ = 4ρ/(3T) ... 4ρ/(3T²) = 2π² g N_s T²/45") are all
  on PDF page 5, whose printed page number is also 5. Page 4 holds Eqs. (1.10) to (1.12). So p. 5 stays. The
  heading of Sec. I B itself begins on p. 3; the plan now cites "Sec. I B" for the section and p. 5 for the passage.
* All other points were checked and adopted: `0 ≤ α₂` in `fmw_slope` (and `guedens`); `IsOpen S` in
  `radiation_scale`; the one-sided `ThermalScale` and two-sided `ThermalScaleAbs`, with the BFM end-of-Sec. III A
  citation (verified in the arXiv PDF) and the corrected strength claims; own-file namespaces and map refs; the
  dropped unused hypotheses (`hT` in `kn_einstein`; `FutureUnit` in `energy_ge`, `fmw_square`, `fmw_slope`,
  `gradient_of_scale`, `beam_gradient`, which need only `T ≥ 0`, `σ ≥ 0` and `Tσ ≤ ρ + p` since `T ω s = T σ ω²`;
  the derivative split off into `Rate`); the reworded `bound_with_inflow` and the sliver step as its own item; the
  M4 ε-point, the `c t₁ > π/2` and `f₀ = 0` cases and the 15 to 20 h budget; `nonneg` listed as an extra input;
  ST's `-(1/4) A'(0)` form (verified in the arXiv PDF, Sec. 5.1); TODO items named by text with HEAD line numbers;
  `hasDerivAt_matrix_iff` attributed to `Raychaudhuri`; `Unit` renamed `FutureUnit`.
