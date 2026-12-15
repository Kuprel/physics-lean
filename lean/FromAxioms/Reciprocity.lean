import FromAxioms.Forces
import FromAxioms.Gauge

/-!
# The last free number of the spin-2 field equation: Feynman's reciprocity

`Forces.conserved_iff` leaves a one-parameter family of two-derivative equations for a
symmetric field `h` that can be fed by a conserved source: `candidate a (-a) c (-c) a`.
`Forces.only_einstein` fixes `c = a` by asking that the equation ignore every change of
coordinates `h → h + k ξ + ξ k` (its hypothesis `hgauge`). That hypothesis is about fields off
the light cone, with `k·ξ ≠ 0`, and the polarization shift `ε → ε + c q` of a free wave never
reaches such fields (`FieldLinks.polarization_shift_fixes_no_equation`). So the polarization
shift cannot supply `hgauge`, and something else must.

This file follows Feynman (Feynman Lectures on Gravitation, 1995, Sections 3.5 to 3.7,
https://doi.org/10.1201/9780429502859). Feynman writes the field equation as the one that comes
from a quadratic action, with a conserved source, and then notes that the equation ignores
changes of coordinates. An equation that comes from an action is reciprocal: the field `h'`
feels the equation applied to `h` exactly as `h` feels the equation applied to `h'`.

* `Reciprocal`: that demand, as a named input. It is not derived from the axioms.
* `gauge_of_reciprocal`: a reciprocal equation that can be fed by a conserved source ignores
  every change of coordinates. Feynman's reason, with no use of the five numbers: a change of
  coordinates `k ξ + ξ k` pairs to zero with every conserved table, reciprocity moves the
  equation onto the other field, and the equation's output is conserved.
* `reciprocal_iff`: within the five-number family, reciprocity says exactly `c = e`.
* `only_einstein_of_reciprocal`: so a conserved reciprocal candidate is a multiple of
  Einstein's. Both inputs can hold (`Forces.einstein_passes`, `einstein_reciprocal`), and
  conservation alone does not give reciprocity (`conserved_not_reciprocal`).
* `reciprocal_iff_gauge`: honesty about strength. Once the source is conserved, reciprocity
  and ignoring changes of coordinates are equivalent: inside the conserved family each says
  `c = a`. The gain is that reciprocity has its own reason (an action) and a published source,
  and it does not mention coordinates.

A second way to say the same demand, in terms of what sources feel:

* `FixesExchange`: two fields that the equation sends to the same source, off the light cone,
  are felt alike by every conserved source. `fixes_exchange_iff_gauge` shows that, once the
  source is conserved, this is again equivalent to ignoring changes of coordinates (with a
  nonzero scale). It restates that demand; it is not a weaker one. This reformulation is the
  project's own and is taken from no paper.
* `einstein_exchange`: for Einstein's equation a conserved source `T'` feels the field of a
  source `T` by `(k·k) (T'·h) = T'·T - (1/2) (tr T') (tr T)`, whichever solution `h` is taken.
* `helicity_sum`: on the light cone that numerator is the sum over the two helicity states `±2`
  of the products of their emission amplitudes (Weinberg 1965, Phys. Rev. 138, B988,
  https://doi.org/10.1103/PhysRev.138.B988).
* `shift_drops_out_of_conserved`: for a conserved source the emission amplitude ignores the
  polarization shift. This is the on-shell face of conservation, and it is where on-shell
  ends: the free number `c` shows only off the light cone.
-/

namespace FromAxioms.Reciprocity

open FromAxioms.Forces

/-- `A·B`: two two-index tables multiplied slot by slot, with the signs of flat spacetime.
For a source `T'` and a field `h` this is how strongly the source feels the field. -/
def pair (A B : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ μ, ∑ ν, sgn μ * sgn ν * A μ ν * B μ ν

/-- A source `T` is conserved for the wave vector `k` when `k·T = 0`. -/
def Conserved (k : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ) : Prop := ∀ ν, contract k T ν = 0

/-! ## Reciprocity -/

/-- **The equation is reciprocal**, as one that comes from a quadratic action is: for every
wave vector `k` and symmetric fields `h`, `h'`, the field `h'` feels the equation applied to
`h` exactly as `h` feels the equation applied to `h'`. This is a named input, not derived from
the axioms. Source: Feynman, Morinigo and Wagner, Feynman Lectures on Gravitation (1995),
Sections 3.5 to 3.7, where the spin-2 field equation is derived from an action
(https://doi.org/10.1201/9780429502859). -/
def Reciprocal (a b c d e : ℝ) : Prop :=
  ∀ (k : Fin 4 → ℝ) (h h' : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
    (∀ μ ν, h' μ ν = h' ν μ) →
    pair h' (candidate a b c d e k h) = pair h (candidate a b c d e k h')

theorem eta_symm (μ ν : Fin 4) : eta μ ν = eta ν μ := by
  by_cases h : μ = ν
  · rw [h]
  · rw [eta_of_ne h, eta_of_ne (Ne.symm h)]

/-- The candidate equation sends a symmetric field to a symmetric table. -/
theorem candidate_symm (a b c d e : ℝ) (k : Fin 4 → ℝ) {h : Fin 4 → Fin 4 → ℝ}
    (hs : ∀ μ ν, h μ ν = h ν μ) (μ ν : Fin 4) :
    candidate a b c d e k h μ ν = candidate a b c d e k h ν μ := by
  simp only [candidate]
  rw [hs μ ν, eta_symm μ ν]
  ring

theorem pureGauge_symm (k ξ : Fin 4 → ℝ) (μ ν : Fin 4) :
    pureGauge k ξ μ ν = pureGauge k ξ ν μ := by
  simp only [pureGauge]
  ring

/-- A change of coordinates `k ξ + ξ k` pairs with a symmetric table `T` through the
divergence `k·T` alone. So it pairs to zero with every conserved table. -/
theorem pair_pureGauge (k ξ : Fin 4 → ℝ) {T : Fin 4 → Fin 4 → ℝ}
    (hs : ∀ μ ν, T μ ν = T ν μ) :
    pair (pureGauge k ξ) T = 2 * ∑ ν, sgn ν * ξ ν * divergence k T ν := by
  simp only [pair, pureGauge, divergence, Fin.sum_univ_four, hs 1 0, hs 2 0, hs 3 0, hs 2 1,
    hs 3 1, hs 3 2]
  ring

/-- Pairing a table `X` with the table that is `1` in the slot `(α, β)` and `0` elsewhere
reads off `sgn α sgn β X α β`. -/
theorem pair_unit (X : Fin 4 → Fin 4 → ℝ) (α β : Fin 4) :
    pair (fun μ ν => (if μ = α then 1 else 0) * (if ν = β then 1 else 0)) X
      = sgn α * sgn β * X α β := by
  fin_cases α <;> fin_cases β <;>
  · simp [pair]

theorem sgn_ne_zero (μ : Fin 4) : sgn μ ≠ 0 := by
  fin_cases μ <;> simp [sgn]

/-- A symmetric table that pairs to zero with every symmetric table is zero. -/
theorem eq_zero_of_pair {X : Fin 4 → Fin 4 → ℝ} (hs : ∀ μ ν, X μ ν = X ν μ)
    (h0 : ∀ H : Fin 4 → Fin 4 → ℝ, (∀ μ ν, H μ ν = H ν μ) → pair H X = 0) (μ ν : Fin 4) :
    X μ ν = 0 := by
  let E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun α β μ' ν' => (if μ' = α then 1 else 0) * (if ν' = β then 1 else 0)
  have hH := h0 (fun μ' ν' => E μ ν μ' ν' + E ν μ μ' ν') (fun μ' ν' => by
    simp only [E]
    ring)
  have hsplit : pair (fun μ' ν' => E μ ν μ' ν' + E ν μ μ' ν') X
      = pair (E μ ν) X + pair (E ν μ) X := by
    simp only [pair, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, pair_unit, pair_unit, hs ν μ] at hH
  have : 2 * (sgn μ * sgn ν) * X μ ν = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_ne_zero two_ne_zero (mul_ne_zero (sgn_ne_zero μ) (sgn_ne_zero ν)))
  · exact h

/-- **Reciprocity and a conserved source give invariance under changes of coordinates**
(Feynman 1995, Sections 3.5 to 3.7). Let the candidate be reciprocal (`hrec`) and send every
symmetric field to a conserved table (`hcons`). Take a change of coordinates `g = k ξ + ξ k`.
For every symmetric `H`, reciprocity gives `H·(K g) = g·(K H)`, and `g` pairs to zero with the
conserved table `K H` (`pair_pureGauge`). So `K g` pairs to zero with every symmetric table and
is zero. This is the hypothesis `hgauge` of `Forces.only_einstein`. The proof does not use the
five numbers.

Both hypotheses can hold: `Forces.einstein_passes` and `einstein_reciprocal`. -/
theorem gauge_of_reciprocal {a b c d e : ℝ}
    (hcons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0)
    (hrec : Reciprocal a b c d e) :
    ∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0 := by
  intro k ξ
  refine eq_zero_of_pair (candidate_symm a b c d e k (pureGauge_symm k ξ)) fun H hH => ?_
  rw [hrec k (pureGauge k ξ) H (pureGauge_symm k ξ) hH,
    pair_pureGauge k ξ (candidate_symm a b c d e k hH)]
  simp [hcons k H hH]

/-- **Reciprocity in the five-number family says `c = e`.** The terms with `a`, `b` and `d`
are reciprocal for every choice. The terms with `c` and `e` trade `(k·h'·k) (tr h)` for
`(tr h') (k·h·k)`, so they match exactly when `c = e`. The test that shows it: the static wave
vector `(0, 1, 0, 0)` with the stresses `tH11` and `tH22`. -/
theorem reciprocal_iff (a b c d e : ℝ) : Reciprocal a b c d e ↔ c = e := by
  constructor
  · intro hrec
    have t := hrec tK tH22 tH11 tH22_symm tH11_symm
    simp only [pair, candidate, contract, contract2, tr, ksq, tK, tH11, tH22,
      Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33, eta_01,
      eta_02, eta_03, eta_10, eta_12, eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32,
      vec4_0, vec4_1, vec4_2, vec4_3] at t
    linarith
  · rintro rfl k h h' hs hs'
    simp only [pair, candidate, contract, contract2, tr, ksq, Fin.sum_univ_four, sgn_0, sgn_1,
      sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33, eta_01, eta_02, eta_03, eta_10, eta_12,
      eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32, hs 1 0, hs 2 0, hs 3 0, hs 2 1,
      hs 3 1, hs 3 2, hs' 1 0, hs' 2 0, hs' 3 0, hs' 2 1, hs' 3 1, hs' 3 2]
    ring

/-- **Einstein's equation is reciprocal.** The witness that `Reciprocal` can hold, together
with `Forces.einstein_passes` for the conserved source. -/
theorem einstein_reciprocal : Reciprocal 1 (-1) 1 (-1) 1 :=
  (reciprocal_iff 1 (-1) 1 (-1) 1).mpr rfl

/-- **Conservation alone does not give reciprocity.** The candidate `(1, -1, 0, 0, 1)` of
`Forces.conserved_not_gauge_invariant` can be fed by a conserved source but is not
reciprocal. So the input `Reciprocal` is not already contained in a conserved source. -/
theorem conserved_not_reciprocal : ¬ Reciprocal 1 (-1) 0 0 1 := by
  rw [reciprocal_iff]
  norm_num

/-- **Only Einstein, from an action.** `Forces.only_einstein` with `hgauge` replaced by the
demand that the equation be reciprocal, as one that comes from an action is. A candidate that
can be fed by a conserved source and is reciprocal is `2 a` times Einstein's tensor. -/
theorem only_einstein_of_reciprocal {a b c d e : ℝ}
    (hcons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0)
    (hrec : Reciprocal a b c d e)
    (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (hsym : ∀ μ ν, h μ ν = h ν μ) (μ ν : Fin 4) :
    candidate a b c d e k h μ ν = 2 * a * einstein k h μ ν :=
  only_einstein a b c d e hcons (gauge_of_reciprocal hcons hrec) k h hsym μ ν

/-- **Given a conserved source, reciprocity says the same as ignoring changes of
coordinates.** Inside the conserved family each one says `c = a`. So the input `Reciprocal`
is not weaker than `hgauge` once the source is conserved; what it adds is a reason (the
equation comes from an action) that does not mention coordinates. -/
theorem reciprocal_iff_gauge {a b c d e : ℝ}
    (hcons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0) :
    Reciprocal a b c d e ↔
      ∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0 := by
  refine ⟨gauge_of_reciprocal hcons, fun hg => (reciprocal_iff a b c d e).mpr ?_⟩
  obtain ⟨_, hc, _, he⟩ := (spin_two_equation_unique a b c d e).mp ⟨hcons, hg⟩
  rw [hc, he]

/-! ## The same demand, said through what sources feel -/

/-- **The equation fixes how one source acts on another.** Take a wave vector `k` off the
light cone (`k·k ≠ 0`) and two symmetric fields `h₁`, `h₂` that the candidate equation sends
to the same source. Then every symmetric conserved source `T'` feels them alike. Once the
source is conserved this is equivalent to ignoring changes of coordinates
(`fixes_exchange_iff_gauge`); it is a restatement, and the project's own. -/
def FixesExchange (a b c d e : ℝ) : Prop :=
  ∀ (k : Fin 4 → ℝ) (h₁ h₂ T' : Fin 4 → Fin 4 → ℝ), ksq k ≠ 0 →
    (∀ μ ν, h₁ μ ν = h₁ ν μ) → (∀ μ ν, h₂ μ ν = h₂ ν μ) → (∀ μ ν, T' μ ν = T' ν μ) →
    Conserved k T' → (∀ μ ν, candidate a b c d e k h₁ μ ν = candidate a b c d e k h₂ μ ν) →
    pair T' h₁ = pair T' h₂

/-- A conserved symmetric source is also conserved in its second slot. -/
theorem conserved_right {k : Fin 4 → ℝ} {T : Fin 4 → Fin 4 → ℝ}
    (hsym : ∀ μ ν, T μ ν = T ν μ) (hT : Conserved k T) (μ : Fin 4) :
    ∑ ν, sgn ν * k ν * T μ ν = 0 := by
  rw [← hT μ]
  exact Finset.sum_congr rfl fun ν _ => by rw [hsym μ ν]

/-- How a conserved source `T'` feels Einstein's equation applied to any field `h`:
`(k·k) (T'·h) + (tr T') (k·h·k - (k·k) tr h)`. -/
theorem pair_einstein {k : Fin 4 → ℝ} {T' : Fin 4 → Fin 4 → ℝ}
    (hsym : ∀ μ ν, T' μ ν = T' ν μ) (hT : Conserved k T') (h : Fin 4 → Fin 4 → ℝ) :
    pair T' (candidate 1 (-1) 1 (-1) 1 k h)
      = ksq k * pair T' h + tr T' * (contract2 k h - ksq k * tr h) := by
  have h2 := conserved_right hsym hT
  linear_combination (norm := skip)
    (-(sgn 0 * contract k h 0) + tr h * sgn 0 * k 0) * hT 0
    + (-(sgn 1 * contract k h 1) + tr h * sgn 1 * k 1) * hT 1
    + (-(sgn 2 * contract k h 2) + tr h * sgn 2 * k 2) * hT 2
    + (-(sgn 3 * contract k h 3) + tr h * sgn 3 * k 3) * hT 3
    + (-(sgn 0 * contract k h 0)) * h2 0 + (-(sgn 1 * contract k h 1)) * h2 1
    + (-(sgn 2 * contract k h 2)) * h2 2 + (-(sgn 3 * contract k h 3)) * h2 3
  simp only [pair, candidate, contract, contract2, tr, ksq, Fin.sum_univ_four, sgn_0, sgn_1,
    sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33, eta_01, eta_02, eta_03, eta_10, eta_12,
    eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32]
  ring

/-- The trace of Einstein's equation applied to any field `h`: `2 (k·h·k - (k·k) tr h)`. -/
theorem tr_einstein (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) :
    tr (candidate 1 (-1) 1 (-1) 1 k h) = 2 * (contract2 k h - ksq k * tr h) := by
  simp only [candidate, contract, contract2, tr, ksq, Fin.sum_univ_four, sgn_0, sgn_1,
    sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33]
  ring

/-- **The exchange of Einstein's equation.** Let `h` be any field that Einstein's equation
`candidate 1 (-1) 1 (-1) 1 = 2 G` sends to the source `T`, at a wave vector `k`. A symmetric
source `T'` conserved at `k` feels it by `(k·k) (T'·h) = T'·T - (1/2) (tr T') (tr T)`. The
right side depends on the sources alone, not on which solution `h` is taken. The factor
`1/2` is the one that on the light cone counts just the two helicity states
(`helicity_sum`). -/
theorem einstein_exchange {k : Fin 4 → ℝ} {T T' h : Fin 4 → Fin 4 → ℝ}
    (hsym : ∀ μ ν, T' μ ν = T' ν μ) (hT : Conserved k T')
    (heq : ∀ μ ν, candidate 1 (-1) 1 (-1) 1 k h μ ν = T μ ν) :
    ksq k * pair T' h = pair T' T - 1 / 2 * tr T' * tr T := by
  have hfun : candidate 1 (-1) 1 (-1) 1 k h = T := funext fun μ => funext fun ν => heq μ ν
  rw [← hfun, pair_einstein hsym hT, tr_einstein]
  ring

/-- **Einstein's equation fixes the exchange.** -/
theorem einstein_fixes_exchange : FixesExchange 1 (-1) 1 (-1) 1 := by
  intro k h₁ h₂ T' hk _ _ hsym hT heq
  have e1 := einstein_exchange (T := candidate 1 (-1) 1 (-1) 1 k h₂) hsym hT heq
  have e2 := einstein_exchange (h := h₂) hsym hT fun _ _ => rfl
  exact mul_left_cancel₀ hk (e1.trans e2.symm)

/-- A field that a conserved candidate `candidate a (-a) c (-c) a` sends to no source at the
static wave vector `(0, 1, 0, 0)`. It is `(c - a) η` plus the change of coordinates with
`ξ = (a - 2c) (0, 1, 0, 0)`. -/
def staticMode (a c : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![a - c, 0, 0, 0], ![0, a - 3 * c, 0, 0], ![0, 0, c - a, 0], ![0, 0, 0, c - a]]

theorem staticMode_symm (a c : ℝ) : ∀ μ ν, staticMode a c μ ν = staticMode a c ν μ := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

/-- `staticMode a c` solves the conserved candidate equation with no source. -/
theorem staticMode_sourceless (a c : ℝ) :
    ∀ μ ν, candidate a (-a) c (-c) a tK (staticMode a c) μ ν = 0 := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [candidate, staticMode, tK, contract, contract2, tr, ksq, Fin.sum_univ_four,
      sgn_0, sgn_1, sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33, eta_01, eta_02, eta_03,
      eta_10, eta_12, eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32, vec4_0, vec4_1,
      vec4_2, vec4_3]
    ring

/-- A static stress along `y` feels `staticMode a c` by `c - a`. -/
theorem pair_staticMode (a c : ℝ) : pair tH22 (staticMode a c) = c - a := by
  simp only [pair, staticMode, tH22, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0,
    vec4_1, vec4_2, vec4_3]
  ring

theorem tK_off_cone : ksq tK ≠ 0 := by
  simp only [ksq, tK, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1, vec4_2,
    vec4_3]
  norm_num

theorem tH22_conserved : Conserved tK tH22 := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [contract, tK, tH22, Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3]
    ring

/-- **A conserved equation that fixes the exchange ignores changes of coordinates.** With a
conserved source, `b = -a`, `e = a`, `d = -c` (`Forces.conserved_iff`). The fields
`staticMode a c` and `0` both solve the equation with no source at the static wave vector
`(0, 1, 0, 0)`, and a static stress feels them by `c - a` and `0`. So `c = a`, and
`Forces.gauge_invariant_iff` gives `hgauge`. -/
theorem gauge_of_fixes_exchange {a b c d e : ℝ}
    (hcons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0)
    (hfix : FixesExchange a b c d e) :
    ∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0 := by
  obtain ⟨hb, he, hd⟩ := (conserved_iff a b c d e).mp hcons
  rw [hb, he, hd] at hfix ⊢
  have hsame : ∀ μ ν, candidate a (-a) c (-c) a tK (staticMode a c) μ ν
      = candidate a (-a) c (-c) a tK (fun _ _ => 0) μ ν := by
    intro μ ν
    rw [staticMode_sourceless]
    simp [candidate, contract, contract2, tr]
  have h := hfix tK (staticMode a c) (fun _ _ => 0) tH22 tK_off_cone (staticMode_symm a c)
    (fun _ _ => rfl) tH22_symm tH22_conserved hsame
  rw [pair_staticMode] at h
  have hca : c = a := by simpa [pair, sub_eq_zero] using h
  exact (gauge_invariant_iff a (-a) c (-c) a).mpr ⟨rfl, hca, by rw [hca]; ring⟩

/-- Scaling the five numbers scales the equation. -/
theorem candidate_scale (a : ℝ) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    candidate a (-a) a (-a) a k h μ ν = a * candidate 1 (-1) 1 (-1) 1 k h μ ν := by
  simp only [candidate]
  ring

/-- For a nonzero scale `a`, a candidate can be fed by a conserved source and fixes the
exchange exactly when it is `a` times Einstein's equation. -/
theorem fixes_exchange_iff {a b c d e : ℝ} (ha : a ≠ 0) :
    ((∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
        ∀ ν, divergence k (candidate a b c d e k h) ν = 0) ∧ FixesExchange a b c d e) ↔
      (b = -a ∧ c = a ∧ d = -a ∧ e = a) := by
  constructor
  · rintro ⟨hcons, hfix⟩
    exact (spin_two_equation_unique a b c d e).mp ⟨hcons, gauge_of_fixes_exchange hcons hfix⟩
  · rintro ⟨hb, hc, hd, he⟩
    rw [hb, hc, hd, he]
    refine ⟨((spin_two_equation_unique a (-a) a (-a) a).mpr ⟨rfl, rfl, rfl, rfl⟩).1, ?_⟩
    intro k h₁ h₂ T' hk hs₁ hs₂ hsym hT heq
    refine einstein_fixes_exchange k h₁ h₂ T' hk hs₁ hs₂ hsym hT fun μ ν => ?_
    have := heq μ ν
    rw [candidate_scale a k h₁, candidate_scale a k h₂] at this
    exact mul_left_cancel₀ ha this

/-- **Given a conserved source, fixing the exchange says the same as ignoring changes of
coordinates with a nonzero scale.** Within the equation at one `k`, `FixesExchange` says that
what the equation leaves free is invisible to conserved sources, and `hgauge` says that the
changes of coordinates are among what it leaves free. Inside the conserved family both say
`c = a`. So `FixesExchange` restates `hgauge` as a demand about what sources feel. (With
`a = 0` the zero equation leaves every field free, and a static stress tells two of them
apart.) -/
theorem fixes_exchange_iff_gauge {a b c d e : ℝ}
    (hcons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0) :
    FixesExchange a b c d e ↔
      ((∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0)
        ∧ a ≠ 0) := by
  constructor
  · intro hfix
    refine ⟨gauge_of_fixes_exchange hcons hfix, fun ha => ?_⟩
    obtain ⟨hb, hc, hd, he⟩ :=
      (spin_two_equation_unique a b c d e).mp ⟨hcons, gauge_of_fixes_exchange hcons hfix⟩
    subst ha
    rw [hb, hc, hd, he] at hfix
    have h := hfix tK tH22 (fun _ _ => 0) tH22 tK_off_cone tH22_symm (fun _ _ => rfl)
      tH22_symm tH22_conserved (fun μ ν => by simp [candidate])
    simp [pair, tH22, Fin.sum_univ_four, sgn_2] at h
  · rintro ⟨hg, ha⟩
    exact ((fixes_exchange_iff ha).mpr
      ((spin_two_equation_unique a b c d e).mp ⟨hcons, hg⟩)).2

/-! ## On the light cone: two helicity states, and the polarization shift -/

/-- Circular polarization of helicity `-1` along z, the partner of `Gauge.pol`. -/
def polBar : Fin 4 → ℂ := ![0, 1, -Complex.I, 0]

/-- The emission amplitude `T(e, e)` of a spin-2 carrier with polarization `e e` from the
source `T`. -/
def amp (T : Fin 4 → Fin 4 → ℝ) (e : Fin 4 → ℂ) : ℂ :=
  ∑ μ, ∑ ν, ((sgn μ * sgn ν * T μ ν : ℝ) : ℂ) * e μ * e ν

/-- A symmetric source conserved at `q = (1, 0, 0, 1)` (`Forces.qUp`) has `T₃ν = T₀ν`, so
every entry is one of `T₀₀, T₀₁, T₀₂, T₁₁, T₁₂, T₂₂`. -/
theorem conserved_qUp_entries {T : Fin 4 → Fin 4 → ℝ} (hsym : ∀ μ ν, T μ ν = T ν μ)
    (hT : Conserved qUp T) :
    T 1 0 = T 0 1 ∧ T 2 0 = T 0 2 ∧ T 2 1 = T 1 2 ∧ T 3 0 = T 0 0 ∧ T 0 3 = T 0 0 ∧
      T 3 1 = T 0 1 ∧ T 1 3 = T 0 1 ∧ T 3 2 = T 0 2 ∧ T 2 3 = T 0 2 ∧ T 3 3 = T 0 0 := by
  have e : ∀ ν, T 3 ν = T 0 ν := fun ν => by
    have := hT ν
    simp only [contract, qUp, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1,
      vec4_2, vec4_3] at this
    linarith
  refine ⟨hsym 1 0, hsym 2 0, hsym 2 1, e 0, ?_, e 1, ?_, e 2, ?_, ?_⟩
  · rw [hsym, e]
  · rw [hsym, e, hsym]
  · rw [hsym, e, hsym]
  · rw [e, hsym, e]

/-- The emission amplitude of helicity `+2` from a symmetric source. -/
theorem amp_pol {T : Fin 4 → Fin 4 → ℝ} (hsym : ∀ μ ν, T μ ν = T ν μ) :
    amp T Gauge.pol = ((T 1 1 - T 2 2 : ℝ) : ℂ) + ((2 * T 1 2 : ℝ) : ℂ) * Complex.I := by
  simp only [amp, Gauge.pol, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1,
    vec4_2, vec4_3, hsym 2 1]
  push_cast
  linear_combination (T 2 2 : ℂ) * Complex.I_sq

/-- The emission amplitude of helicity `-2` from a symmetric source. -/
theorem amp_polBar {T : Fin 4 → Fin 4 → ℝ} (hsym : ∀ μ ν, T μ ν = T ν μ) :
    amp T polBar = ((T 1 1 - T 2 2 : ℝ) : ℂ) - ((2 * T 1 2 : ℝ) : ℂ) * Complex.I := by
  simp only [amp, polBar, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1,
    vec4_2, vec4_3, hsym 2 1]
  push_cast
  linear_combination (T 2 2 : ℂ) * Complex.I_sq

/-- **On the light cone, Einstein's exchange counts just the two helicity states.** For
symmetric sources `T`, `T'` conserved at `q = (1, 0, 0, 1)`, the numerator
`T'·T - (1/2) (tr T') (tr T)` of `einstein_exchange` is, up to the factor `4` from the length
of the unnormalized polarizations `(0, 1, ± i, 0)`, the sum over helicities `±2` of the
complex conjugate of the amplitude for `T'` times the amplitude for `T`. This is the check of
Weinberg (1965, Phys. Rev. 138, B988) that the exchange between conserved sources carries the
massless spin-2 particle and nothing else at the pole. -/
theorem helicity_sum {T T' : Fin 4 → Fin 4 → ℝ} (hs : ∀ μ ν, T μ ν = T ν μ)
    (hs' : ∀ μ ν, T' μ ν = T' ν μ) (hT : Conserved qUp T) (hT' : Conserved qUp T') :
    starRingEnd ℂ (amp T' Gauge.pol) * amp T Gauge.pol
        + starRingEnd ℂ (amp T' polBar) * amp T polBar
      = 4 * ((pair T' T - 1 / 2 * tr T' * tr T : ℝ) : ℂ) := by
  have hreal : pair T' T - 1 / 2 * tr T' * tr T
      = (T' 1 1 - T' 2 2) * (T 1 1 - T 2 2) / 2 + 2 * T' 1 2 * T 1 2 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := conserved_qUp_entries hs hT
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := conserved_qUp_entries hs' hT'
    simp only [pair, tr, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, a1, a2, a3, a4, a5,
      a6, a7, a8, a9, a10, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
    ring
  rw [hreal, amp_pol hs, amp_pol hs', amp_polBar hs, amp_polBar hs']
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  linear_combination (-8 * (T' 1 2 : ℂ) * (T 1 2 : ℂ)) * Complex.I_sq

/-- **For a conserved source the polarization shift drops out.** For a symmetric source
conserved at `q = (1, 0, 0, 1)`, the emission amplitude does not notice the shift
`ε → ε + c q` of the polarization, for every complex `c`. This is the on-shell face of
conservation. It concerns only `k` on the light cone, where every candidate equation already
agrees (`FieldLinks.polarization_shift_fixes_no_equation`); the free number `c` of the
equation shows only off the light cone. -/
theorem shift_drops_out_of_conserved {T : Fin 4 → Fin 4 → ℝ} (hsym : ∀ μ ν, T μ ν = T ν μ)
    (hT : Conserved qUp T) (c : ℂ) :
    amp T (Gauge.pol + c • Gauge.qC) = amp T Gauge.pol := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := conserved_qUp_entries hsym hT
  simp only [amp, Gauge.pol, Gauge.qC, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1, vec4_2, vec4_3, a1, a2,
    a3, a4, a5, a6, a7, a8, a9, a10]
  push_cast
  ring

end FromAxioms.Reciprocity
