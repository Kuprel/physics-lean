# Handoff: relational clocks, stage 9 (quantum matter and gravity)

Last updated 2026-12-20 by Claude (Opus 5.5). Keep this file current: whoever
works on this program next should update it whenever the state changes.

## Read this first

- **Scope.** This file covers stage 9 of the relational clocks project:
  two-level quantum clocks whose mean energy sources the expansion that sets
  their own readings. The project map is `docs/RelationalRoadmap.md`, the prose
  is `docs/QuantumFeedback.md` and the proofs are `lean/math/EventFeedback*.lean`.
- **Other sessions.** A separate session owns U23, AdS/CFT, droplets, orbital
  vacancies and black hole counts. Do not edit its files, and keep the two
  projects distinct.
- **Uncommitted work.** The working tree holds much uncommitted and untracked
  work from both sessions, including all of `docs/`, `relational/` and the
  `EventFeedback*` files. Never run a blanket `git add`, `reset`, `clean` or
  `checkout`. Nothing from stage 9 is committed. Commit only when the user asks.
- **Start here.** `EventFeedbackCount` is compiled and passes the check but
  is not yet in the docs or an audit. Finish that bookkeeping first (see
  **Current state**), then pick from **Open directions**. The conductor
  directory was deleted; the build recipe says how to make a new one.
- **What the user wants.** Testable predictions and high-level explanations.
  No experiments are requested. Make no priority claims. A verified
  implication inside a model does not show that nature obeys it.

## Rules for proofs

- `lean/math/` holds pure mathematics. Proofs may use only `propext`,
  `Classical.choice` and `Quot.sound`: no new axioms, no `sorry` and no
  `native_decide`. State model conditions as explicit hypotheses. See
  `docs/ORGANIZATION.md`.
- Lean goes in `lean/`, prose in `docs/` and viewers in `relational/`.
- Builds use `-DautoImplicit=false -DwarningAsError=true`, so unused variables
  and other linter warnings fail the build.
- `lean/math/All.lean` is shared with another session. Only insert import
  lines, in sorted position.
- **Compiling.**
  - Compile on `brett@conductor`, not on the local Mac.
  - Name every remote process `jepa`.
  - Keep this project's remote disk use below 1 GB.
  - Stop only processes you started, by process id, never by name.
  - Leave other sessions' directories alone: `/var/tmp/brett-jepa-n18.*`,
    `-replay55.*` and `-u23.*`.
  - Delete your remote directory when the work ends.
  - Batch fixes between compiles.
- Check every `ring` or `linear_combination` identity with sympy before
  compiling.

## The model

- **Clocks and source.** Two two-level clocks, matter and light, have Born
  populations that act as a fluid. Its density is `A/a^3 + B/a^4` and its
  pressure is `B/(3a^4)`, where `a` is the size of the homogeneous space.
- **Response.** The fluid sources the expansion through a natural local
  metric response, `T : Lovelock.Natural`. Every such response is the
  Einstein tensor with a coupling `κ` and a vacuum term `Λ`, written
  `T.Represents Λ κ`. `Calibrated T κ` is the case `Λ = 0`.
- **Histories.** A `History` uses an arbitrary time label `t` with lapse `N`.
  `η` is light (conformal) time and `τ` is proper time; `H` and `K` are the
  expansion rate and its proper-time derivative.
- **Readings.** Readings are fringe returns `1 - 2p(1-p)(1 - cos z)`, with
  `z = m τ` for the matter clock and `z = ν η` for the light clock.
- **The example `probe`.**
  - Parameters: `m = 3/4`, `ν = 1`, matter chance `24/25`, light chance
    `7/25`, so `A = 18/25` and `B = 7/25`.
  - Readings: light `499/625` and matter `577/625` at the first event, then
    light `247/625` at a later event.
  - These give `η_s = π/3`, `τ_s = 2π/3` and `η_t = 2π/3`.
  - With a calibrated response the fourth (matter) return is `601/625`, with
    `κ = 75/π^2`.

## What is proved

Every module below compiled on conductor, and the check prints only the three
standard axioms for each listed theorem.

| Module | Main results |
|---|---|
| Spin, Source, Scale, History, Motion, Frame, Gravity, Gauge, Coupled (Codex) | Clocks, source, Einstein frame and coupled histories in any time label |
| Readout | Three readings predict the fourth (601/625) and recover `κ` |
| Tolerance | `Pair.stable`; `probe_tolerates`: inputs within ±1/1000 put the fourth within 7/625 |
| Composition | half-cycle inverse `unfringeOn`; `probe_composition`: four readings give the matter share 18/25 |
| Launch | `Coupled.constants`: `κ = -6K₀/(3A+4B)`, `Λ = 3H₀² - κ(A+B)`; `calibrated_iff`; `attracts_iff` (`K₀ < 0` means the expansion rate is falling, not deceleration); `probe_launch` |
| Vacuum | sign lemma `chain`; `Coupled.vacuum`; `probe_vacuum`: the fourth return is >, = or < 601/625 exactly as `Λ` is >, = or < 0 |
| Curvature | `sectionalJet`, `einstein_sectional`; `Pair.Curved` (spatial curvature `k`); `Curved.rate_law`: `a³(2H²+K) = κA/6 + 2Λa³/3 - ka`; `Curved.departure`; `probe_curvature`; `probe_open`: with a calibrated response the fourth return is above 601/625 iff `k < 0` (open), equal iff flat and below iff `k > 0` (closed) |
| Separate | `gap_roots`: `α(Ax+B)+βx²+γx⁴` with three distinct positive zeros is zero (Cramer, pure algebra); `gap_sign`: with `γ > 0` and two positive zeros it is positive beyond the second (intermediate value theorem on `s⁴p(1/s)`); `gap_pair`: `α(Ax+B)+βx²` with two positive zeros is zero; `History.three_meets`, `.two_meets`, `.overtakes_two`; `Curved.speed`: `(a²H)² = (κ(Aa+B)+Λa⁴)/3 - ka²`; `Curved.three_events`: agreement at three positive light times forces equal `κ`, `Λ`, `k` and agreement everywhere; `Curved.two_events`: after agreement at two, the larger `Λ` is ahead at every later light time whatever `κ` and `k`, and equal `Λ` forces equal `κ`, `k`; `Coupled.two_events` (flat, two events); `probe_certifies`: with light `121/625` at a third event, returns `601/625` and `(577+24√2)/625` hold iff `Λ = k = 0`, and if only the first holds then `Λ`, `k` are nonzero with the same sign; `probe_sixth_order`; `probe_orders`: with the fourth return at `601/625`, the sixth is above or below `(577+24√2)/625` exactly as `Λ > 0` or `Λ < 0`, and `k` has the sign of `Λ` |
| Predict | `Curved.launch`: `H₀² = (κ(A+B)+Λ)/3 - k`, `K₀ = k - κ(3A+4B)/6`; `Curved.launch_rates` (three events) and `Coupled.launch_rates` (flat, two events) fix the launch rates; `probe_seventh` (light 247/625 on the second half cycle gives light time 4π/3); `probe_reference_cubic`; `probe_three`: the six readings force `κ = strength`, `Λ = k = 0` and the calibrated cubic at every positive light time; `probe_launch_rates`: `H₀ = 5/π`, `K₀ = -41/π²`; `probe_eighth`: seven readings predict the eighth, matter `529/625` at light time `4π/3` (proper time `28π/3`, matter phase `7π`, the minimum of the return) |
| Identify | `Pair.Coupled.identify`: two histories agreeing in proper time at one positive light time; the larger `Λ` gives the larger proper time later, and equal `Λ` forces equal `κ` and equal proper times; `probe_identifies`: among responses reproducing the three readings, `Λ₁ < Λ₂` iff the fourth returns are ordered the same way, so four readings fix `Λ` and `κ` |
| Interval | Light units `X = η/π`, `T = τ/π`, `R = πa²H`, `K = κπ²`, `L = Λπ²` (`Flat`, `probe_light_units`); generic `stays` (first exit), `passes` (chain with a strict fit), `cubes_spread`, `poly`/`slope` coefficient lists, `Mesh.holds`; barriers `Flat.lower`, `Flat.upper`, chain `Flat.track_to` (any later event; `Flat.track` is its case at light time 2/3), launch-rate bounds `Flat.rate_above` and `Flat.rate_below`; `Flat.above`/`Flat.below`; `probe_interval`: with `|Λ|π² ≤ 1/10` and `D = τ_t/π - 20/9`, `19L/50 < D < 41L/100` for `Λ > 0` and `2L/5 < D < 9L/25` for `Λ < 0`; `probe_ratio`: `100/41 < Λπ²/D < 25/9` |
| Window | Barriers to light time 1 (the third event, light 121/625): `posRoofLate` (mesh, 35 nodes) and `negFloorLate` (second derivative exactly `9 - negRoof³/30`, monotone by a 4-node mesh); `Flat.above_late`: `23L/5 < T - 5 < 109L/20` for `0 < L ≤ 1/20`; `Flat.below_late`: `24L/5 < T - 5 < 43L/10` for `-1/20 ≤ L < 0`; `probe_window`: in flat space `21/2 < D₃/D₂ < 29/2` with `D₃ = τ_w/π - 5`; `probe_detects`: in a curved model, `D₂ ≠ 0` and a ratio outside the window give `k ≠ 0` |
| Bent | Curved light units `Bent X T a R w K L k b` (slope of `R` is `3K/25 + 2La³/3 - ka`, launch `3R(0)² = K + L - 3k`, with `k` here meaning `kπ²`; `probe_bent_units`); two-sided first exit `stays_two`; `Mesh.holds_on` (mesh on `[0, E]`); `Bent.compare`, `Bent.launch_rate`; `Bent.between` (floor and roof at once); `Bent.track_at` (chain with gap polynomials `ψ` for `L` and `χ` for `k`); `Bent.crude`: `43/10 < R(0) < 57/10`; `Bent.boot` (barriers on `[0, s]`); algebra `rate_upper`, `rate_lower`, `floor_push`, `roof_push`, `start_up`, `start_down`, `gap_lower`, `gap_upper` |
| Closed, Open | One quadrant per sign of `Λ` and `k`: degree-7 floor and roof (`posClosedFloor` etc.), mesh certificates at two corners of the quadrant (`*_corner₀`, `*_corner₁`, 423 nodes in all), gap polynomials `*LowVac`, `*LowCurv`, `*HighVac`, `*HighCurv`; `Bent.posClosed_rates` etc. give `R(0)` between linear forms in `L` and `k`; `Bent.posClosed`, `Bent.negClosed`, `Bent.posOpen`, `Bent.negOpen`: `D₂ = T(t) - 20/9` and `D₃ = T(b) - 5` strictly between linear forms in `L` and `k` (three decimals), for `|L| ≤ 1/30`, `|k| ≤ 1/3` |
| Sign | `probe_region`: the four quadrant brackets at the probe level (`D₂`, `D₃` between linear forms in `Λπ²`, `kπ²`); `ratio_closed`, `ratio_open`; `probe_sign`: with `|Λ|π² ≤ 1/30`, `|k|π² ≤ 1/3` and `D₂ ≠ 0`, `D₃/D₂ ≤ 21/2` gives `k D₂ < 0` and `D₃/D₂ ≥ 29/2` gives `k D₂ > 0` (the flat case `k = 0` comes from `probe_detects`) |
| Single | `inside_window` (ratio algebra); `probe_calibrated_gap` (`Λ = 0`, flat: `D₂ = 0`); `probe_curvature_window`: `Λ = 0`, `k ≠ 0`, `|k|π² ≤ 1/3` give `6 < D₃/D₂ < 32/5` (intersect the two `Λ`-sign brackets at `Λ = 0`); `probe_detects_vacuum`: `D₂ ≠ 0` and a ratio outside `(6, 32/5)` give `Λ ≠ 0`, with no bound on `Λ`; `probe_which`: if `Λ = 0 ∨ k = 0` (and `|Λ|π² ≤ 1/20`), a ratio below `21/2` means curvature only and above `32/5` vacuum term only; `probe_both`: a ratio in `(32/5, 21/2)` shows `Λ ≠ 0` and `k ≠ 0` |
| Signs | `ratio_sign` (a sign from brackets on each side of a window); `probe_vacuum_sign`: same hypotheses as `probe_sign`, `D₃/D₂ ≤ 59/10` gives `ΛD₂ < 0`, `≥ 32/5` gives `ΛD₂ > 0` (59/10, not 6: the rounded (−,+) brackets alone fail at 6); `probe_signs`: both signs outside the two windows |
| Record | `phase_below` (IVT: a continuous phase starting below `c` that never equals `c` before `t` is `≤ c` at `t`); `probe_halves` (events `0 < s < t`): light ≠ `121/625` on `[0, t)`, matter ≠ `529/625` on `[0, s)`, = `529/625` somewhere in `[0, t]`, ≠ `1` on `(0, t)` give `s ∈ C.D`, `l₀ l₁ m₁ b₀ b₁ n₀ n₁`; `probe_last_half`: light ≠ `121/625` on `[0, w)` gives `t ∈ C.D`, `c₀ c₁`; `probe_recorded_vacuum`, `probe_recorded_signs`: the vacuum reading and both signs with records in place of half cycles. Pitfall: pass `(φ := fun y => 3/4*C.τ y)` explicitly, or the unifier picks `φ := (3/4 * ·)` |
| Margin | `fringe_rises` (matter return increasing on the half cycle `[π, 2π]`); `probe_fit` (any `probe.Motion`): readings within `1/1000` give `h > 0` fitting the calibrated cubic at `s`, whose forecast at `t` has matter phase in `[π, 2π]` and return within `7/625` of `601/625`; `probe_margin`: flat, any natural response, readings within `1/1000` and the half cycles of `probe_vacuum`: fourth return `> 608/625` gives `Λ > 0`, `< 594/625` gives `Λ < 0`, no bound on `Λ`; `probe_curved_margin` (via `Curved.departure`; the case `Λ = k = 0` goes through `probe_margin` on `r.flat`): `> 608/625` gives `Λ > 0 ∨ k < 0`, `< 594/625` gives `Λ < 0 ∨ k > 0`; `probe_open_margin`: calibrated response, `> 608/625` gives `k < 0`, `< 594/625` gives `k > 0`; `probe_recorded_margin`: the flat test with records |
| Later | `Pair.Coupled.cubic` (any `P`: `Λ = 0` and a fit at one event give the cubic at every event; the zero case of `probe_vacuum` made general); `fringe_rises_late` (matter return increasing on `[11π, 12π]`); `sixth_window` (`cos(π/3 ± π/200)` against `1/2 ∓ 5/384`); `later_phases`: inputs within `1/1000` of `247/625` (light, `[0, π]`), `601/625` (matter, `[π, 2π]`) at `t` and `499/625` (light, `[π, 2π]`) at `w` give `η_t ∈ 2π/3 ± π/1000`, `3τ_t/4 ∈ 5π/3 ± π/200`, `η_w ∈ 5π/3 ± π/1000`; `later_rate` (`H = hπ ∈ [124/25, 126/25]`), `later_forecast` (`|3W/4 - 35/3| ≤ 1/7`), `later_return` (`[580/625, 617/625]`, via `cos(10π/21) = sin(π/42) ≥ 1/16` and `cos(4π/21) = 1 - 2sin²(2π/21) ≤ 5/6`); `probe_later_fit`; `probe_later_vacuum` (exact readings, cubic with `h = 5/π` fitted at `t`, forecast `τ_w = 140π/9`, matter phase `35π/3`: the return is `>`, `=`, `<` `601/625` iff `Λ >`, `=`, `< 0`; needs `44π/3 ≤ τ_w ≤ 16π`); `probe_later_margin` (`> 617/625` gives `Λ > 0`, `< 580/625` gives `Λ < 0`), `probe_later_curved_margin`, `probe_later_open_margin` |
| Turns | `next_return` (continuous strictly increasing `φ`, `cos φ = 1` at `a` and `b` and nowhere in `(a, b)`: `φ b = φ a + 2π`); `five_returns` (returns to 1 exactly at `x₁ < ⋯ < x₅` in `(0, w)`, `cos φ = -1` somewhere in `[x₅, w]`, `φ 0 = 0`: `11π ≤ φ w ≤ 12π`); `probe_later_halves` (records give `t ∈ C.D`, the half cycles at `t` and `π ≤ η_w ≤ 2π`, `44π/3 ≤ τ_w ≤ 16π`); `probe_recorded_later_vacuum`, `probe_recorded_later_margin`, `probe_recorded_later_open_margin`. Pitfall: state the conclusion of `five_returns` with a type ascription (`have mw : 11*π ≤ 3/4*C.τ w ∧ … := five_returns (φ := fun y => 3/4*C.τ y) …`), or `linarith` sees beta-redexes as atoms |
| Count | `count_lower` (strictly increasing `φ`, `φ 0 ≥ 0`, `cos φ = 1` at the points of a `List.Pairwise (· < ·)` list in `(0, w]`: `2π·length ≤ φ w`; induction on the list); `count_upper` (continuous `φ`, `φ 0 < 2π`, every `y ∈ (0, w]` with `cos φ y = 1` in a list: `φ w < 2π(length + 1)`; IVT plus `Finset.card_le_card`, no monotonicity needed); `probe_matter_phase`; `second_strict`, `later_strict` (the fitted cubic phase lies strictly inside `(π, 2π)` and `(11π, 12π)`, from the fringe bounds); `count_second`, `count_later`; `probe_count`, `probe_curved_count`, `probe_open_count` (second event: a return to 1 on `(0, t]` gives `Λ > 0` (`∨ k < 0`), no minimum `529/625` on `(0, t]` gives `Λ < 0` (`∨ k > 0`)); `probe_later_count`, `probe_later_curved_count`, `probe_later_open_count` (later event: six returns to 1 on `(0, w]` give `Λ > 0` (`∨ k < 0`), minima only at five listed moments give `Λ < 0` (`∨ k > 0`)); `probe_later_counted_margin` (at most five returns and six minima put the matter phase in `[11π, 12π]`, then the `617/580` thresholds apply). All with inputs within `1/1000` and no bound on the constants. Minima are handled as returns of `φ + π` (`cos_add_pi`) |
| Robust | `probe_band` (matter phase within `9π/400` of `5π/3` gives a return within `7/1250` of `601/625`); `probe_robust`: for `|Λ|π² ≤ 1/30`, `|k|π² ≤ 1/3` the fourth return lies within `7/1250` of `601/625` (cases `k ≠ 0` from `probe_region`, `k = 0` from `probe_interval` and `probe_vacuum`); a fixed background forecasts `577/625` |
| Locate | `probe_constants`: in each sign case `Λπ²` and `kπ²` strictly between linear forms in `D₂`, `D₃` (e.g. `Λ ≥ 0`, `k > 0`: `-37.3D₂ + 2.75D₃ < kπ² < -50.1D₂ + 4.52D₃`; coefficients from scratch `curved/interval_round.py`, each bound a nonnegative combination of the brackets); `coupling_between` (launch condition turns launch-rate bounds into coupling bounds); `probe_coupling`: from the first two events only, `κπ²` between `3r² - Λπ² + 3kπ²` at the two rate bounds `r` of `*_rates`, per sign case (non-strict signs) |

Numerical notes, not proved: `Λ = ±0.05` moves the fourth return by about
`±17.6/625`, and `k = ±0.05` by about `∓2.3/625`. One return therefore cannot
separate `Λ` from `k`.
The linear response of the interval theorem is `D ≈ c*·Λπ²` with
`c* = 623627/1607445 ≈ 0.38796` (scratch numerics), inside both proved
brackets `(0.38, 0.41)` and `(0.36, 0.40)`. At the third event, `D₃/D₂` is about 11.4 to 13.0
for a vacuum term alone with `|L| ≤ 0.05` and about 6.2 for curvature
alone (scratch `sixth/num.py`).

## How Identify works (`lean/math/EventFeedbackIdentify.lean`)

Its tools compare any two histories, so later modules can reuse them.

- **Rate law.** Under the response `(a²H)² = (κ(Aa+B) + Λa⁴)/3`
  (`Coupled.speed`), so the rate of the size against light time is a function
  of the size alone.
- **Compare at equal light time.** The proof inverts light time and the size
  using `Rising`, `invOn`, `HasDerivAt.of_local_left_inverse` and
  `StrictMonoOn.continuousWithinAt_*_of_exists_between`.
  - At each light time, the history ahead in size is the one that reached
    that size earlier (`History.behind`).
  - The gap between the light times at which the two histories reach a size
    is `reachGap`. Its rate has the sign of `F₂ - F₁` (`sign_gap`,
    `History.reach_gap`), which changes sign at most once (`Fluid.crossing`).
- **Use the common event.** Rolle's theorem gives a light time where the sizes
  agree (`History.meet`). From there the size gap stays positive
  (`History.overtakes`), and the proper-time gap increases.
- `History.separate` and `History.agree` handle equal vacuum terms. All of
  these take the squared rate as an arbitrary function `F` of the size.

**Also in the file.**
- `Fluid.squared Λ κ x = (κ(Ax+B) + Λx⁴)/3` is the squared rate. The name
  `Fluid.rate` was taken by Readout.
- `Fluid.crossing` and `Fluid.above` give the sign facts about it.
- `Rising.inv_cont` and `Rising.inv_deriv` handle the inverse of any function
  that is continuous on `[p,q]` with a positive derivative inside.
- `settles_on`, `grows_on` and `flat_on` are the sign lemmas on an interval
  with derivatives needed only inside.

## How Interval works (`lean/math/EventFeedbackInterval.lean`)

- **Light units.** `Flat X T a R w K L b` packages, on `[0, b]`:
  `X' = w`, `T' = w·a`, `a' = w·R`, `R' = w·(3K/25 + 2La³/3)`, `w > 0`,
  `R > 0`, `X(0) = T(0) = 0`, `a(0) = 1`, `3R(0)² = K + L`. Here
  `3K/25 = κπ²·A/6` with `A = 18/25`. `probe_light_units` builds it from a
  coupled probe history, with `w = N/(aπ)`.
- **Polynomials** are coefficient lists: `poly`, `slope` (derivative
  coefficients), `poly_slope`, and `Flat.along` composes with `X`.
- **Pinning `R(0)`.** `Flat.compare` orders `T` against
  `X + R(0)X²/2 + KX³/50 + (2L/3)S(X)` whenever `L(a³ - S‴(X))` keeps a
  sign. With `S = X³/6` (since `a ≥ 1`) the fit `T(1/3) = 2/3` gives
  `R(0) < 5` for `L > 0` and `R(0) > 5` for `L < 0`. With `S` the triple
  antiderivative of a bootstrap roof cubed, it gives `R(0) ≥ 5 - 0.211L`
  (`L > 0`) and `R(0) < 5.027` (`L < 0`). For `L < 0` the second half
  cycle (`T(b) ≤ 8/3`) first gives `a(s) ≤ 6`, hence `R(0) < 6.11`.
- **Barriers.** `Flat.lower` (compare `β''(X)` with the slope of `R`)
  and `Flat.upper` (the same, but conditional on `a ≤ β(X)`, closed by
  the first-exit lemma `stays`) trap the scale between polynomials in `X`.
- **Chain.** `Flat.track` runs the chain
  `f₀ = ε(T - T₀(X) - Lψ(X))`, with `T₀ = X + 5X²/2 + 3X³/2` (the
  calibrated cubic: `T₀(1/3) = 2/3`, `T₀(2/3) = 20/9`) and
  `ψ‴ = (2/3)β³ + c₃`. `passes` needs:
  - a monotone `εL(a³ - β(X)³)`, from `cubes_lower` or `cubes_upper`;
  - the start condition `ε(R(0) - 5 - Lc₂) > 0 → ε(3K/25 - 9 - Lc₃) > 0`;
  - a strict fit `ε(-Lψ(1/3)) > 0`.
- **Data.** `posBoot`, `posFloor`, `posRoof`, `negBoot`, `negRoof` and
  `negFloor` are the barriers, with gap polynomials `*Gap` and
  `*BootCube`. The design scripts are in
  `/private/tmp/claude-501/s/613820470676/scratchpad/interval/`:
  - `gen.py` designs the barriers; its `c₂` fixed point runs in floats,
    because exact fractions blow up;
  - `emit.py` rounds;
  - `emit_lean.py` verifies every inequality in exact arithmetic and
    prints the Lean data.

  The scripts may have been cleared.
- **Meshes.** Two polynomial inequalities on `[0, 2/3]`, `posRoof_holds`
  and `negFloor_holds`, use 39-node mesh certificates (`Mesh`,
  `norm_num [Mesh]`) and `Mesh.holds`, since both sides increase.
- **Range.** `|L| ≤ 1/10` is a hypothesis. It is used in the start
  conditions and the roof steps. There is no existence theory: the bounds
  hold for every history that reaches the readings.

## How Bent, Closed, Open and Sign work

- **Launch rate in three steps.** `Bent.crude` uses `a(s) ≤ 6` (from
  `T(t) ≤ 8/3`) and `|2La³/3 - ka| ≤ 34/5` to get `43/10 < R(0) < 57/10`.
  `Bent.boot` then holds the scale between `1 + 4.3X + 2.2X²` and
  `1 + 5.7X + 7X²` on `[0, s]`, and `launch_rate` with the triple
  antiderivatives `bootFloorCube`, `bootRoofCube`, `bootFloorLine`,
  `bootRoofLine` gives `(R(0)-5)(R(0)+30)` between linear forms in `L`, `k`.
  `rate_upper`/`rate_lower` turn that into `R(0)` between `5 + cL + ek`.
- **Barriers with two parameters.** `floor_push` and `roof_push` reduce the
  barrier inequality at any `(L, k)` of a quadrant to two corners: the vacuum
  term enters linearly (`L = θ·Lc`, `θ ∈ [0,1]`) and the curvature term with a
  fixed sign (`hk`). Each corner is one mesh certificate `N ≤ P` with `N`, `P`
  increasing on `[0,1]` (`Mesh.holds_on`).
- **Chain.** `Bent.track_at` runs `ε(T - T₀(X) - Lψ(X) - kχ(X))` with
  `ψ‴ = (2/3)β³ + c₃` and `χ‴ = -γ + d₃`; monotonicity of `εL(a³ - β³)` and
  `-εk(a - γ)` comes from `cubes_lower`/`cubes_upper` and `gap_lower`/
  `gap_upper`. `start_up`/`start_down` are the start conditions.
- **Sign.** The brackets imply each ratio claim by a nonnegative
  combination (checked by an exact Farkas computation before compiling), so
  `linarith` closes it.
- **Design scripts.** `/private/tmp/claude-501/s/613820470676/scratchpad/curved/`
  (may have been cleared): `cA.py` (launch-rate data), `cE.py` (barrier LP,
  meshes, gaps, outward rounding; result `cE_7_10000_0.016.pkl`), `cF.py`
  (cone LP for the ratio claims) and `gen.py`, which re-verifies every
  inequality in exact arithmetic and writes `EventFeedbackClosed.lean` and
  `EventFeedbackOpen.lean`. Degree 5 barriers fail; degree 6 leaves a margin
  of only 0.27 in one claim.

## Bookkeeping after a module compiles

1. **Check file.** Update `lean/checks/CheckEventFeedback.lean`: add the
   import and the `#print axioms` lines.
2. **All.lean.** Insert the import line, in sorted position.
3. **Audit.**
   - Write a new `docs/audits/<name>-<date>.json` that extends the latest one,
     now `docs/audits/feedback-turns-2026-12-20.json`. Keep the older
     reports.
   - Verify every hash in the previous report's `source_sha256` against the
     local tree. Only `checks/CheckEventFeedback.lean` should differ, plus any
     feedback module you changed on purpose (the window audit lists
     `EventFeedbackInterval.lean`, refactored; the sign audit changed only
     the check). The combined count stays
     valid because only CheckEventFeedback imports feedback modules.
   - Digest: SHA-256 over the paths sorted by path component, each followed by
     a NUL byte and the file's bytes. `previous_sources_sha256` is the previous
     report's `all_sources_sha256`. Reports before `event-feedback` have no
     top-level `all_sources_sha256`, so do not compare against them.
   - Record the counts the check prints ("Checked N declarations including M
     proofs in K math modules"), all `#print axioms` lines and the net new
     names, and add those to the previous `combined`.
   - The generator used last time was
     `/private/tmp/claude-501/s/613820470676/scratchpad/audit/make_audit14.py`
     (with `digest.py` beside it). It may have been cleared; the JSON
     layout of `feedback-turns-2026-12-20.json` is the template.
   - Before adding the import to `All.lean`, scan the new names against the
     Feedback modules outside the new module's imports (Composition,
     Tolerance, Curvature, Identify, Separate, Predict). `probe_flat` was
     taken by Tolerance.
4. **Docs.**
   - `docs/QuantumFeedback.md`: a section per result, the table "What the
     modules supply", "What remains open" and the Verification counts.
   - `docs/RelationalRoadmap.md`: intro, stage 9 row, item 39, verification
     table, combined-audit paragraph and "The next theoretical test".
   - `docs/README.md`: the quantum feedback sentence.

**Current state.** Everything through `EventFeedbackTurns` is in
`All.lean`, the check, the docs (`QuantumFeedback.md` introduction summary,
curved-space section, tolerance, records, margin, later-event and counted
turns sections, module table, open questions; roadmap stage 9 row, item
39, next test and audit paragraph; README) and the audit
`docs/audits/feedback-turns-2026-12-20.json`. The check reports 45
modules, 2,946 declarations, 2,451 proofs and 196 axiom lines, all
standard (one line is wrapped in the log; the audit's regex reads it). The
combined count over the 18 relational checks is 14,691 declarations,
11,052 proofs and 540 modules. The audit came from a clean build of all 45
modules on conductor (all_sources_sha256 `515580bf…`).

**Last module, not yet documented or audited.** `EventFeedbackCount`
(counts of matter turning points give the sign of the vacuum term, or of
`Λ` against `k`, with no bound on the constants; see the table above)
compiled on conductor after one fix and is in `All.lean` and the check.
The check then printed "Checked 2962 declarations including 2467 proofs in
46 math modules" and 210 `depends on axioms` lines, all
`[propext, Classical.choice, Quot.sound]`, with no warnings. That run was
incremental, not a clean build, and no audit records it. Still to do:
a section in `docs/QuantumFeedback.md` (after "A later event reads the
vacuum term finely"), a module-table row, the header link, the lake line,
"What remains open" (the later reading is no longer limited to small
constants when counts disagree with the calibrated ones), the roadmap
(stage 9 row, item 39, next test, verification table, audit paragraph),
`docs/README.md`, and then a clean 46-module build and an audit
`docs/audits/feedback-count-<date>.json` that extends
`feedback-turns-2026-12-20.json` (new path
`lean/math/EventFeedbackCount.lean`; the check changed). The docs give the
check's current counts (46 modules, 2,467 proofs; the lake line includes
`physics.EventFeedbackCount`) and say that the combined audit (11,052 proofs
in 540 modules) predates the counting module. The viewer `relational/QuantumFeedback.html` draws the
region for chosen constants from a numerical integration and applies the
proved intervals, coupling bounds and windows, and (panel 04) the later
test of `probe_later_curved_margin` with a "Later event" preset;
`node relational/check.mjs` checks at 80 grid points that its numbers obey
every proved inequality it applies, and on a 25 by 25 grid that every
later-test verdict is right. Nothing is committed.

## Conductor build recipe

The private remote directory `/var/tmp/brett-jepa-feedback.4VeU8I3c` was
deleted at the end of the 2026-12-20 session. It held copies of the 46
sources (the modules named in the comment below, under `math/`), the check
(under `checks/`), this Makefile and a `jepa-sh` wrapper, about 123 MB with
build outputs. To build again, make a new private directory with
`mktemp -d /var/tmp/brett-jepa-feedback.XXXXXXXX`, copy those files with
`rsync`, and run a clean build. A clean build of 45 modules and the check
took about 19 minutes at load 400 on 128 cores. Name every process `jepa`,
stay under 1 GB, stop only your own processes by pid, and delete the
directory when done. Leave `/var/tmp/brett-jepa-n18.*`, `-replay55.*` and
`-u23.*` alone: other sessions use them. The wrapper `jepa-sh` is two
lines:

```bash
#!/bin/bash
exec -a jepa /bin/bash "$@"
```

The Makefile builds the chain against the shared, read-only Mathlib of
another directory:

```make
L := /home/brett/orchestra.6TceeNbfHyDT/lean
TC := /home/brett/orchestra.6TceeNbfHyDT/lean-4.33.0-linux
PKG := $(L)/.lake/packages
export LEAN_PATH := $(CURDIR)/build:$(PKG)/mathlib/.lake/build/lib/lean:$(PKG)/batteries/.lake/build/lib/lean:$(PKG)/aesop/.lake/build/lib/lean:$(PKG)/Qq/.lake/build/lib/lean:$(PKG)/proofwidgets/.lake/build/lib/lean:$(PKG)/plausible/.lake/build/lib/lean:$(PKG)/importGraph/.lake/build/lib/lean:$(PKG)/LeanSearchClient/.lake/build/lib/lean:$(PKG)/Cli/.lake/build/lib/lean
LEAN := $(TC)/bin/lean
SHELL := $(CURDIR)/jepa-sh
OPTS := -DautoImplicit=false -DwarningAsError=true
define rule
build/math/$(1).olean: math/$(1).lean $(foreach d,$(2),build/math/$(d).olean)
	@mkdir -p build/math logs
	@( exec -a jepa $(LEAN) $(OPTS) -o build/math/$(1).olean -i build/math/$(1).ilean math/$(1).lean ) > logs/$(1).log 2>&1 || { echo "FAIL $(1)"; cat logs/$(1).log; exit 1; }
endef
# One rule per module, each naming its imports, in dependency order:
# Forces, Curvature (Forces), FlatConnection (Curvature);
# EventFeedbackSpin, Source, Scale, History, Motion; LovelockAffinity, LovelockFrame,
# Lovelock; EinsteinJetIdentity, EinsteinJetTensor, EinsteinJetSymmetry,
# EinsteinNatural, EinsteinCalibration; FlatCurvature, FlatEvolution; EventFeedbackFrame (EinsteinCalibration FlatEvolution),
# Gravity (Scale Frame), Gauge (History Gravity), Coupled (Motion Gauge),
# Readout (Coupled), Tolerance, Composition, Launch (each Readout),
# Vacuum (Launch), Curvature (Vacuum), Identify (Curvature), Separate (Identify),
# Predict (Separate), Interval (Vacuum), Window (Interval Separate),
# Bent (Window), Closed (Bent), Open (Bent), Sign (Closed Open),
# Locate (Sign), Robust (Sign), Single (Sign), Signs (Single), Record (Signs),
# Margin (Record Tolerance Vacuum), Later (Margin), Turns (Later), Count (Turns).
$(eval $(call rule,EventFeedbackCurvature,EventFeedbackVacuum))
$(eval $(call rule,EventFeedbackIdentify,EventFeedbackCurvature))
$(eval $(call rule,EventFeedbackSeparate,EventFeedbackIdentify))
$(eval $(call rule,EventFeedbackPredict,EventFeedbackSeparate))
$(eval $(call rule,EventFeedbackInterval,EventFeedbackVacuum))
$(eval $(call rule,EventFeedbackWindow,EventFeedbackInterval EventFeedbackSeparate))
$(eval $(call rule,EventFeedbackBent,EventFeedbackWindow))
$(eval $(call rule,EventFeedbackClosed,EventFeedbackBent))
$(eval $(call rule,EventFeedbackOpen,EventFeedbackBent))
$(eval $(call rule,EventFeedbackSign,EventFeedbackClosed EventFeedbackOpen))
$(eval $(call rule,EventFeedbackLocate,EventFeedbackSign))
$(eval $(call rule,EventFeedbackRobust,EventFeedbackSign))
$(eval $(call rule,EventFeedbackSingle,EventFeedbackSign))
$(eval $(call rule,EventFeedbackSigns,EventFeedbackSingle))
$(eval $(call rule,EventFeedbackRecord,EventFeedbackSigns))
$(eval $(call rule,EventFeedbackMargin,EventFeedbackRecord EventFeedbackTolerance EventFeedbackVacuum))
$(eval $(call rule,EventFeedbackLater,EventFeedbackMargin))
$(eval $(call rule,EventFeedbackTurns,EventFeedbackLater))
$(eval $(call rule,EventFeedbackCount,EventFeedbackTurns))
new: build/math/EventFeedbackPredict.olean build/math/EventFeedbackLocate.olean build/math/EventFeedbackRobust.olean build/math/EventFeedbackCount.olean  # plus the other leaf modules
check: new checks/CheckEventFeedback.lean
	@( exec -a jepa $(LEAN) $(OPTS) checks/CheckEventFeedback.lean ) > logs/check.log 2>&1 || { echo "FAIL check"; cat logs/check.log; exit 1; }
```

Run `make -j8 check` under `nohup ./jepa-sh -c '...'`. Wait for `EXIT` in the
log, then verify that every `depends on axioms` line in `logs/check.log` reads
exactly `[propext, Classical.choice, Quot.sound]`.

The local shell is zsh, which does not split `$VAR` into words. Loop over a
module list in a bash script, or the sync silently copies nothing.

## Open directions, most promising first

Done on 2026-12-20: **separating `Λ` from curvature**
(`EventFeedbackSeparate.lean`): three events fix `κ`, `Λ` and `k`, and
after two the sign of `ΔΛ` orders every later proper time. Also done:
**launch rates** from separated events (`EventFeedbackPredict.lean`), in
the uniqueness sense, and an explicit eighth reading (529/625). Numerics
with the fourth return held at 601/625 by tuning `k` (scratch `sep2.py`,
not proofs): `Λ = ±0.005`, `k ≈ ±0.041` give sixth returns near
`619.1/625` and `601.2/625` against the flat `610.9/625`. At `Λ = 0.02`
the matter phase leaves its half cycle (`τ ≈ 5.57π > 16π/3`), so the sign
theorem's hypothesis fails there.

Done on 2026-12-20: **the interval for `Λ`** in flat space
(`EventFeedbackInterval.lean`, see "How Interval works"). For
`|Λ|π² ≤ 1/10`, the fourth return puts `Λπ²` within factors `41/38`
(`Λ > 0`) or `10/9` (`Λ < 0`). Also done: **the window for the sixth
return** (`EventFeedbackWindow.lean`): in flat space with
`0 < |Λ|π² ≤ 1/20`, `21/2 < D₃/D₂ < 29/2`, so a ratio outside shows
`k ≠ 0` (`probe_detects`). Design scripts:
`/private/tmp/claude-501/s/613820470676/scratchpad/sixth/` (`emit6.py`
verifies every number exactly; `num.py` integrates the equations).

Done on 2026-12-20: **curved-space brackets and the sign of `k`**
(`EventFeedbackBent`, `Closed`, `Open`, `Sign`). For `|Λ|π² ≤ 1/30` and
`|k|π² ≤ 1/3`, `probe_region` bounds `D₂` and `D₃` by linear forms in
`(Λπ², kπ²)` in each sign case, and `probe_sign` reads the sign of `k`
from the side of the window. Scratch `curved/region.py` (numerics, not
proofs) shows what the region gives: curvature alone with `kπ² = 0.1`
puts `kπ²` in `[0.094, 0.106]`; `Λπ² = 0.03`, `kπ² = 0.1` gives
`Λπ² ∈ [0.026, 1/30]`, `kπ² ∈ [0.063, 0.136]`; inside the window
(`Λπ² = 0.03`, `kπ² = 0.01`) the sign of `k` is undecided.

Done on 2026-12-20: **explicit intervals, the coupling and a robust
forecast** (`EventFeedbackLocate`, `EventFeedbackRobust`). `probe_constants`
solves the brackets for `Λπ²` and `kπ²` (linear forms in `D₂`, `D₃`);
`probe_coupling` bounds `κπ²` from the first two events (curvature alone
`kπ² = 0.1` gives `κπ² ∈ (75.50, 75.62)`, numerics `75.56`, scratch
`curved/coupling_check.py`); `probe_robust` keeps the fourth return within
`7/1250` of `601/625` for the whole box.

Done on 2026-12-20: **the curvature window** (`EventFeedbackSingle`):
`6 < D₃/D₂ < 32/5` with `Λ = 0`, `k ≠ 0`, so the ratio detects a vacuum
term and, with one constant present, says which. Then **both signs**
(`EventFeedbackSigns`): the window `(59/10, 32/5)` gives the sign of `Λ`
as `(21/2, 29/2)` gives that of `k`; outside both windows the ratio and
the sign of `D₂` give both signs. Exact Fourier–Motzkin check of every
case: scratch `signs/fm.py`. Numerics on a grid (viewer code): ratios are
above 6.14 when `ΛD₂ ≥ 0` and below 6.22 when `ΛD₂ ≤ 0`. Then **records
replace half cycles** (`EventFeedbackRecord`): counting turning points of
each return since the launch (IVT) gives every half-cycle hypothesis at
light times up to `π`, so the vacuum reading and both signs need only the
readings and records. The later event of `EventFeedbackLater` (light time
`5π/3`, matter phase in `[11π, 12π]`) takes counted records
(`EventFeedbackTurns`): the matter return equals 1 at exactly five moments
`x₁ < ⋯ < x₅` of `(0, w)` (stated as an iff), then reaches `529/625` in
`[x₅, w]`; the light return reaches `121/625` by `w` and never returns
to 1. `next_return` (phase advances by exactly `2π` between consecutive
returns to 1; IVT plus `cos_eq_one_iff`) chains five times.

Done on 2026-12-20: **the vacuum sign at finite precision**
(`EventFeedbackMargin`). Flat space, any natural response, no bound on
`Λ`: with the first three readings within `1/1000`, a fourth return above
`608/625` gives `Λ > 0` and one below `594/625` gives `Λ < 0`
(`probe_margin`, records version `probe_recorded_margin`). Proof: fit the
calibrated cubic at the first event (IVT in `h` on `[0, 10]`), bound its
forecast with `rate_window`, `phase_forecast` and `probe_late` from
Tolerance, compare proper time with the cubic by `Coupled.vacuum`, use
injectivity of `Fluid.rate` for `Λ = 0`, and finish with `fringe_rises`
(matter return increasing on `[π, 2π]`). The same fit with
`Curved.departure` gives the curved version (`probe_curved_margin`) and,
under the calibrated response, the sign of `k` (`probe_open_margin`).
Numerics (viewer code, not proofs): the thresholds sit near
`Λπ² = +0.185` and `-0.186` (flat), and near `kπ² = -1.57` and `+1.47`
(calibrated, `Λ = 0`), far outside the `|k|π² ≤ 1/3` box.

Done on 2026-12-20: **a later event reads the vacuum term finely**
(`EventFeedbackLater`). The same proof with the cubic fitted at the second
event (light `247/625`, matter `601/625`) and the matter return read at a
later event (light `499/625` on the light clock's second half cycle, light
time `5π/3`, matter phase `35π/3`, again `601/625`). No barriers: only
`Coupled.vacuum`/`Curved.departure` and interval arithmetic on the cubic
(window checks in exact fractions before compiling). Numerics (scratch
`later/later2.mjs`, not proofs): at `1/1000` the later return detects
`Λπ² > 0.00142` or `< -0.00148` (against `±0.19` at the second event) and,
calibrated, `kπ² < -0.088` or `> 0.089` (against `-1.57`, `+1.47`). The
matter phase stays in `[11π, 12π]` only for `Λπ² ∈ (-0.0072, 0.0031)`
(flat) and `kπ² ∈ (-0.199, 0.415)` (calibrated, `Λ = 0`).

Done on 2026-12-20: **counts decide the sign for any constants**
(`EventFeedbackCount`). The fitted cubic phase lies strictly inside the
calibrated half cycle, so a matter phase outside it, which counts of
returns to 1 and of minima reveal, decides the sign of `Λ` (flat), of
`Λ` against `k` (curved) and of `k` (calibrated), with no bound on the
constants. Only when the counts agree with the calibrated history is the
fine reading needed. Numerics (scratch `later/counts.mjs`, viewer
integrator, not proofs): the later-event counts disagree for
`Λπ² > 0.0031` or `< -0.0072` (flat) and `kπ² < -0.19` or `> 0.41`
(calibrated), so with the `617/580` reading the later event decides the
sign of `Λ` whenever `|Λ|π²` exceeds about `0.0015`, as long as the
history reaches that event. The second-event matter phase stays in
`[π, 2π]` for `Λπ² ∈ [-0.2, 0.5]` and `kπ² ∈ [-1, 2]`, so second-event
counts matter only for large constants. For `Λπ² ≳ 0.04` (flat) the scale
factor diverges before light time `5π/3`: conformal time is bounded under
accelerated expansion, so the light clock never reaches the later event
(reached light time, in units of `π`: 2.24 at `Λπ² = 0.01`, 1.94 at
`0.02`, 1.68 at `0.04`).

Candidate next steps found on 2026-12-20, besides those below:

- **A light clock that stalls.** A theorem that the light phase stays
  below a bound, so a later light event never occurs, only if `Λ > 0`
  (flat, any natural response) would turn the cutoff above into a test.
  Check first whether `History` lets the domain end at a finite light
  time, and what happens for `Λ < 0` (recollapse ends an expanding
  history).
- **A precision law.** Replace the fixed `1/1000` by a symbolic `δ ≤ δ₀`:
  windows `|x - x₀| ≤ c·δ` from a lower bound on the slope of the fringe
  (MVT), then linear bounds through the cubic fit, giving thresholds
  `601/625 ± C·δ`. At `δ = 1/1000` the constants are about `C = 11`
  (second event, `7/625`) and `C = 26` (later event, `16/625`, upper side).
- **Separating `Λ` from `k` at finite precision.** Numerically, the
  second-event and later-event sign tests weigh roughly `Λ - k/8` and
  `Λ - k/61` (thresholds `Λπ² ≈ ±0.19`, `kπ² ≈ ∓1.5` and `Λπ² ≈ ±0.0015`,
  `kπ² ≈ ∓0.089`). The second-event noise is too large to separate them,
  so a separation at `1/1000` needs a second sensitive reading (light
  time `4π/3` or `7π/3`) and quantitative barriers to light time `5π/3`
  or beyond.
- **Exact first-order response.** Around the calibrated cubic, the
  first-order response of `T(X)` to `Λ` and to `k` (with the launch rate
  refitted at the first event) solves linear equations with polynomial
  coefficients, so it is a polynomial in `X` (degree 9) with rational
  coefficients. That would give exact linear sensitivities, such as
  `dD/dΛπ²` at each event, to compare with the brackets.

1. **Launch rates (cheap).** `πH₀` and `π²K₀ = kπ² - (41/75)κπ²` bounds
   from the `*_rates` lemmas and `probe_coupling`, at the probe level.
2. **Readings with a tolerance.** All curved-space theorems use exact
   readings. A tolerance needs barrier constants with slack, and the third
   event is a bad place for one: it sits at the minimum of the light
   return (121/625 at light time π), so a reading error `ε` moves the
   inferred light time by about `0.7√ε` (in units of π) and `D₃` by about
   `7√ε`. Numerics (scratch `sixth/late.py`, not proofs) suggest a later
   third event instead: light `499/625` on the second half cycle (light
   time `5π/3`) is off the turning points of both clocks (calibrated matter
   return `601/625`, phase `35π/3`), and there `dD/dΛπ² ≈ 141` and
   `dD/dkπ² ≈ -2.7` (against `4.7` and `-0.29` at light time π), while
   reading errors move `D` by only about `26ε`. The cost: the ranges must
   shrink to keep the matter phase in its half cycle (`D` must stay in
   `(-0.89, 0.44)`; at `|Λ|π² = 1/30` it reaches `11`, and even the box
   `|Λ|π² ≤ 1/400`, `|k|π² ≤ 1/10` reaches `0.65`, so the half cycle would
   be a hypothesis), and barriers must reach light time `5π/3`, where the
   scale is about 22. After that move the fourth return becomes the
   bottleneck: its gap carries noise of about `12ε` against a curvature
   signal of `0.047kπ²`, so `kπ²` would come out with noise of about
   `300ε` (against order `√ε` now).
3. **Sharper or wider.** The flat brackets for `D/(Λπ²)` are
   `(0.38, 0.41)` and `(0.36, 0.40)`, around the numerical `0.388`, and
   the curved ones are rounded to three decimals. Higher-degree barriers
   would narrow them (`cE.py` with `n = 8` or `10` already gives more
   margin). A wider range of `Λ` needs
   new barriers and a check that the matter phase stays in its half
   cycle.
4. **Derive the response.** Replace the classification of natural
   responses with a condition on the probabilities themselves. This is
   the hard, open direction.

## Lean pitfalls seen in this Mathlib (db584cd6, Lean 4.33.0)

- `ring` treats `(2*(A+B))⁻¹` as an atom unrelated to `(A+B)⁻¹`. Supply
  `mul_inv_cancel₀` facts and close with `linear_combination`.
- `le_or_lt` no longer exists; use `le_or_gt`.
- `HasDerivAt.neg` produces the Pi negation `-f`, so rewrite with
  `Pi.neg_apply`.
- `HasDerivAt.comp` with a lambda derivative leaves beta-redexes. State the
  intended form with `show` before `linear_combination`.
- Dot notation needs the structure argument to be explicit. Lemmas in
  `History` take `C` explicitly for that reason.
- `ring` expands `(v₁*v₂*(v₁+v₂))⁻¹` into the inverse of a sum and does not
  simplify `a⁻¹⁻¹`. Write products of separate inverses, and rewrite with
  `inv_div` first.
- Dot notation on a type ascription `(fun … : ContinuousOn f s).comp` sees
  the lambda's Pi type and picks `Function.comp`. Use a `have` instead.
- An implicit function argument cannot be inferred from a beta-redex
  `(fun x => …) (C.a t)`. Name the function with a `def`, as with
  `Fluid.squared`.
- Check names for clashes before compiling, for example
  `grep -n "def NAME" lean/math/EventFeedback*.lean`. `History.order` and
  `Fluid.rate` were already taken.
- With `-DwarningAsError=true`, an unused simp argument fails the build.
  Unfolding `scaled` needs only `Nat.cast_one` and `Nat.cast_add`, not
  `Nat.cast_ofNat`.
- Write `|Λ| * π^2` with spaces: `|Λ|*π^2` lexes `|*` as one token.
- Lambda arguments passed by name, such as `(e₁ := fun y => …)`, leave
  beta-redexes in expected types. State each derivative as
  `have d : ∀ y ∈ Icc 0 c, HasDerivAt (fun y => …) (…) y` and let the
  lemma infer its functions from those.
- In zsh, `for n in $names` does not split, and a pattern with newlines
  becomes several grep patterns. Read names line by line with
  `while read n`.
