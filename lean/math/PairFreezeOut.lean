import math.GasFlux

/-!
# Pair annihilation in a radiation background

A discrete-velocity gas with one massive bin at rest and two opposite
radiation bins of energy m. The sole reaction is χχ ↔ γ₊γ₋. It changes
particle number by two and has no single-χ decay. The bath is held at
Maxwell–Boltzmann occupation b exp(-m/T). Use x = m/T as scale factor.
The comoving abundance Y is x³ times the proper number density.
-/
namespace Theory.PairFreezeOut
noncomputable section
open Matrix MeasureTheory Real BoltzmannCollision PremiseLinks

abbrev Bin := Fin 3

@[simp] private theorem third {α : Type*} (a b c : α) : ![a,b,c] 2 = c := rfl

def momentum (m : ℝ) : Bin → Four := ![![m,0,0,0], ![m,m,0,0], ![m,-m,0,0]]
def reaction : Channel Bin := ((0,0),(1,2))
def count : Bin → ℝ := ![1,0,0]

theorem conserved (m : ℝ) : elastic (momentum m) (Measure.dirac reaction) := by
  rw [elastic, ae_dirac_iff (Set.toFinite _).measurableSet]
  funext i
  fin_cases i <;> norm_num [momentum, reaction, Forces.vec4_2, Forces.vec4_3]

/-- An isolated particle cannot decay into the two radiation bins.
The reverse event and forward event preserve parity of the dark count. -/
theorem stable (m : ℝ) (hm : 0 < m) :
    momentum m 0 ≠ momentum m 1 + momentum m 2 ∧
    (count reaction.1.1 + count reaction.1.2) -
      (count reaction.2.1 + count reaction.2.2) = 2 := by
  refine ⟨fun h => ?_, by norm_num [reaction,count]⟩
  have he : m = m + m := congrFun h 0
  linarith

def populations (n b x : ℝ) : Bin → ℝ := ![n, b * exp (-x), b * exp (-x)]
def source (r b x n : ℝ) :=
  collision (ENNReal.ofReal r • Measure.dirac reaction) (populations n b x) count

theorem collision_term {r : ℝ} (hr : 0 ≤ r) (b x n : ℝ) :
    source r b x n = -2 * r * (n^2 - (b * exp (-x))^2) := by
  rw [source, collision, integral_smul_measure, ENNReal.toReal_ofReal hr, integral_dirac]
  norm_num [transfer, pair, reaction, populations, count]
  ring

def equilibrium (b x : ℝ) := x^3 * (b * exp (-x))

/-- Flat expanding branch, with the radiation density proportional to
x⁻⁴. H is the Hubble rate and h its normalization at x=1. -/
theorem radiation_clock {x h H : ℝ} (hx : 0 < x) (hh : 0 < h) (he : 0 ≤ H)
    (friedmann : H^2 = h^2 / x^4) : x * H = h / x := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, friedmann]
  field_simp

def rhs (rate b x y : ℝ) := rate / x^2 * (equilibrium b x ^ 2 - y^2)

/-- Number balance in an expanding comoving cell yields the freeze-out
ODE. The factor two counts the two massive particles in each collision. -/
theorem freeze_out {h H b r x : ℝ} (hx : 0 < x) (hh : 0 < h) (he : 0 ≤ H)
    (hf : H^2 = h^2 / x^4) (hr : 0 ≤ r) {Y : ℝ → ℝ}
    (balance : HasDerivAt Y
      (x^3 * source r b x (Y x / x^3) / (x * H)) x) :
    HasDerivAt Y (rhs (2*r/h) b x (Y x)) x := by
  rw [radiation_clock hx hh he hf, collision_term hr] at balance
  convert balance using 1
  unfold rhs equilibrium
  field_simp
  ring

open Set Filter Topology

private theorem comparison {s : ℝ} (f d : ℝ → ℝ)
    (hd : ∀ x ≥ s, HasDerivAt f (d x) x) (hp : ∀ x ≥ s, 0 ≤ d x) :
    MonotoneOn f (Ici s) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ici s)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => hp x (interior_subset hx)

private theorem decreases {s b : ℝ} (hs : 3 ≤ s) (hb : 0 ≤ b) :
    AntitoneOn (equilibrium b) (Ici s) := by
  have hd (x : ℝ) : HasDerivAt (equilibrium b) ((3-x) * x^2 * (b * exp (-x))) x := by
    have h := (hasDerivAt_pow 3 x).fun_mul (((hasDerivAt_id' x).fun_neg.exp).const_mul b)
    have ha : (3-x) * x^2 * (b * exp (-x)) =
        (↑(3 : ℕ) * x^(3-1 : ℕ)) * (b * exp (-x)) + x^3 * (b * (exp (-x) * -1)) := by
      norm_num
      ring
    rw [ha]
    exact h
  intro x hx y hy hxy
  have hn := comparison (s := s) (fun x => -equilibrium b x)
    (fun x => -((3-x) * x^2 * (b * exp (-x)))) (fun x _ => (hd x).neg) (by
      intro t ht
      apply neg_nonneg.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by positivity))
  exact neg_le_neg_iff.mp (hn hx hy hxy)

/-- Integrate a one-sided bound A/x² using its primitive. -/
private theorem change_bound {s C : ℝ} {Y d : ℝ → ℝ} (hs : 0 < s)
    (hd : ∀ x ≥ s, HasDerivAt Y (d x) x)
    (hb : ∀ x ≥ s, d x ≤ C / x^2) (x : ℝ) (hx : s ≤ x) :
    Y x + C / x ≤ Y s + C / s := by
  have h := comparison (s := s) (fun t => -(Y t + C/t)) (fun t => -(d t - C/t^2))
    (by
      intro t ht
      have h₁ := (hasDerivAt_const t C).fun_div (hasDerivAt_id' t) (hs.trans_le ht).ne'
      simpa only [zero_mul, mul_one, zero_sub, zero_add, neg_div, sub_eq_add_neg] using
        ((hd t ht).fun_add h₁).fun_neg)
    (fun t ht => neg_nonneg.mpr (sub_nonpos.mpr (hb t ht)))
  exact neg_le_neg_iff.mp (h (mem_Ici.mpr le_rfl) hx hx)

/-- Starting with a measured mismatch δ at decoupling, let Q denote the
equilibrium abundance there and B = Q+δ+λQ²/s. The error of freezing
at Q is at most δ+λB²/s at every later epoch. In particular for exact
matching and λQ/s ≤ ε, it is at most ε(1+ε)² Q. -/
theorem sudden {s b k δ : ℝ} {Y : ℝ → ℝ}
    (hs : 3 ≤ s) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hy : ∀ x ≥ s, 0 ≤ Y x)
    (hδ : |Y s - equilibrium b s| ≤ δ)
    (hode : ∀ x ≥ s, HasDerivAt Y (rhs k b x (Y x)) x) :
    let Q := equilibrium b s
    let B := Q + δ + k * Q^2 / s
    ∀ x ≥ s, |Y x - Q| ≤ δ + k * B^2 / s := by
  intro Q B
  have hs' : 0 < s := by linarith
  have hq : 0 ≤ Q := by unfold Q equilibrium; positivity
  have hε := (abs_nonneg _).trans hδ
  have hQB : Q ≤ B := by
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hε) (by positivity)
  have up (t : ℝ) (ht : s ≤ t) : rhs k b t (Y t) ≤ k * Q^2 / t^2 := by
    have he : equilibrium b t ≤ Q := decreases hs hb (mem_Ici.mpr le_rfl) ht ht
    have hp : 0 ≤ equilibrium b t := by
      have := hs'.trans_le ht
      unfold equilibrium
      positivity
    rw [rhs, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ hp he _)) hk) (sq_nonneg _)
  have hbound (t : ℝ) (ht : s ≤ t) : Y t ≤ B := by
    have hh := change_bound hs' hode up t ht
    have h0 := div_nonneg (mul_nonneg hk (sq_nonneg Q)) (hs'.trans_le ht).le
    dsimp only [B,Q] at *
    linarith [(abs_le.mp hδ).2]
  intro t ht
  have hdown (x : ℝ) (hx : s ≤ x) : -rhs k b x (Y x) ≤ k * B^2 / x^2 := by
    rw [rhs, div_mul_eq_mul_div, ← neg_div, ← mul_neg, neg_sub]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (sq_nonneg _)).trans
      (pow_le_pow_left₀ (hy x hx) (hbound x hx) _)) hk) (sq_nonneg _)
  have hl := change_bound hs' (fun x hx => (hode x hx).fun_neg) hdown t ht
  have h0 := div_nonneg (mul_nonneg hk (sq_nonneg B)) (hs'.trans_le ht).le
  have h1 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hQB 2) hk) hs'.le
  have hu := hbound t ht
  change |Y s - Q| ≤ δ at hδ
  change Y t ≤ Q + δ + k * Q^2 / s at hu
  rw [abs_le] at hδ ⊢
  constructor <;> linarith

theorem controlled {s b k ε : ℝ} {Y : ℝ → ℝ}
    (hs : 3 ≤ s) (hb : 0 ≤ b) (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hy : ∀ x ≥ s, 0 ≤ Y x) (match_at : Y s = equilibrium b s)
    (weak : k * equilibrium b s / s ≤ ε)
    (hode : ∀ x ≥ s, HasDerivAt Y (rhs k b x (Y x)) x) (x : ℝ) (hx : s ≤ x) :
    |Y x - equilibrium b s| ≤ ε * (1 + ε)^2 * equilibrium b s := by
  let Q := equilibrium b s
  have hs' : 0 < s := by linarith
  have hq : 0 ≤ Q := by unfold Q equilibrium; positivity
  have ht := sudden hs hb hk hy (δ := 0) (by simp [match_at]) hode x hx
  rw [zero_add, add_zero] at ht
  have hB : Q + k * Q^2 / s ≤ (1 + ε) * Q := by
    change k * Q / s ≤ ε at weak
    rw [show k * Q^2 / s = k * Q / s * Q by ring, add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right weak hq)
  apply ht.trans
  calc
    _ ≤ k * ((1 + ε) * Q)^2 / s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hB 2) hk) hs'.le
    _ = (k * Q / s) * ((1+ε)^2 * Q) := by ring
    _ ≤ ε * ((1+ε)^2 * Q) := mul_le_mul_of_nonneg_right weak (by positivity)
    _ = _ := by rw [mul_assoc]

/-- Apply the bound directly to the number balance with the actual
binary channel and a radiation-dominated expansion history. -/
theorem from_reaction {s b r h ε : ℝ} {H Y : ℝ → ℝ}
    (hs : 3 ≤ s) (hb : 0 ≤ b) (hr : 0 ≤ r) (hh : 0 < h) (hε : 0 ≤ ε)
    (hy : ∀ x ≥ s, 0 ≤ Y x) (match_at : Y s = equilibrium b s)
    (weak : (2*r/h) * equilibrium b s / s ≤ ε)
    (expansion : ∀ x ≥ s, 0 ≤ H x ∧ (H x)^2 = h^2 / x^4)
    (balance : ∀ x ≥ s, HasDerivAt Y
      (x^3 * source r b x (Y x / x^3) / (x * H x)) x) (x : ℝ) (hx : s ≤ x) :
    |Y x - equilibrium b s| ≤ ε * (1 + ε)^2 * equilibrium b s :=
  controlled hs hb (by positivity) hε hy match_at weak (fun t ht =>
    freeze_out (by linarith) hh (expansion t ht).1 (expansion t ht).2 hr (balance t ht)) x hx
end
end Theory.PairFreezeOut

namespace Theory.PairFreezeOut
noncomputable section
open Matrix MeasureTheory Real BoltzmannCollision PremiseLinks

theorem spectrum (m : ℝ) (hm : 0 < m) :
    EnergyFloor (GasFlux.levels (momentum m)) 0 ∧
    Wigner.interval (momentum m 0) = -m^2 ∧
    Wigner.interval (momentum m 1) = 0 ∧ Wigner.interval (momentum m 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q,n,rfl⟩
    have he : momentum m q 0 = m := by fin_cases q <;> rfl
    rw [he]
    positivity
  all_goals
    try rw [show momentum m 2 = ![m,-m,0,0] from rfl]
    norm_num [Wigner.interval, momentum, Forces.vec4_2, Forces.vec4_3]
end
end Theory.PairFreezeOut
