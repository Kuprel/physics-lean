import FromAxioms.WardTraces

/-!
# Chiral charge tests in a heat-regulated spectral model

Use two orthogonal unit flux planes. In each plane the spin levels
are (2k+1)|q| ∓ q and the degeneracy per unit area in flux units is
|q|. The finite graded heat trace tends to q, including either sign
and zero. The four-dimensional charge insertion therefore contributes
q³. A separate gravitational background has paired nonzero modes and
a species-independent zero-mode imbalance.

These are hypotheses on the spectra of the probes. The calculation
does not derive those backgrounds from a continuum chiral field theory.
The consistency test uses the regulated phase before taking the limit.
-/
namespace FromAxioms.ChiralRegulator
open Real Finset Filter Topology Charges AnomalyTraces WardTraces
noncomputable section

def level (q σ : ℝ) (k : ℕ) := (2*(k:ℝ)+1)*|q| - σ*q
def plane (τ q : ℝ) (N : ℕ) :=
  |q| * ∑ k ∈ range N, (exp (-τ * level q 1 k) - exp (-τ * level q (-1) k))

theorem finite (τ q : ℝ) (N : ℕ) :
    plane τ q N = q * (1 - exp (-2*τ*|q|)^N) := by
  let h : ℕ → ℝ := fun k => exp (-2*τ*|q|)^k
  have hh (k : ℕ) : h k = exp (k * (-2*τ*|q|)) := (exp_nat_mul _ k).symm
  have hs : 1 - exp (-2*τ*|q|)^N = ∑ k ∈ range N, (h k - h (k+1)) := by
    rw [sum_range_sub']
    simp [h]
  rw [plane,hs,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [hh,hh,Nat.cast_add,Nat.cast_one,level,level]
  rcases le_total 0 q with hq|hq
  · rw [abs_of_nonneg hq]
    congr 2 <;> ring_nf
  · rw [abs_of_nonpos hq]
    ring_nf

theorem index_limit {τ : ℝ} (hτ : 0 < τ) (q : ℝ) :
    Tendsto (plane τ q) atTop (𝓝 q) := by
  rw [show plane τ q = fun n => q * (1 - exp (-2*τ*|q|)^n) from funext (finite τ q)]
  by_cases hq : q = 0
  · subst q
    simp
  have h0 : -2*τ*|q| < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hτ) (abs_pos.mpr hq)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr h0)
  simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub ht).const_mul q

/-- The pairing of nonzero modes can be any permutation at each cutoff. -/
structure Background where
  plus : ℕ
  minus : ℕ
  modes : ℕ → ℝ
  pairing : ∀ N, Equiv.Perm (Fin N)

def index (B : Background) := (B.plus : ℝ) - B.minus

def curved (B : Background) (τ : ℝ) (N : ℕ) :=
  ((B.plus:ℝ) + ∑ i : Fin N, exp (-τ * B.modes i)) -
  ((B.minus:ℝ) + ∑ i : Fin N, exp (-τ * B.modes (B.pairing N i)))

theorem zero_modes (B : Background) (τ : ℝ) (N : ℕ) :
    curved B τ N = index B := by
  rw [curved,Equiv.sum_comp (B.pairing N) (fun i : Fin N => exp (-τ * B.modes i)),
    add_sub_add_right_eq_sub,index]

def insertion (B : Background) (τ g q : ℝ) (N : ℕ) :=
  q * (plane τ q N * plane τ q N + g^2 * curved B τ N)

theorem insertion_limit {τ : ℝ} (hτ : 0 < τ) (B : Background) (g q : ℝ) :
    Tendsto (insertion B τ g q) atTop (𝓝 (q^3 + g^2 * index B * q)) := by
  have ht := index_limit hτ q
  unfold insertion
  simp only [zero_modes]
  rw [show q^3 + g^2 * index B * q = q * (q * q + g^2 * index B) by ring]
  exact ((ht.mul ht).add_const _).const_mul _

def traceAt (B : Background) (τ : ℝ) (l : List Kind) (g : Kind → ℝ) (a b u t : ℝ) (N : ℕ) :=
  (l.map fun k => weights k (fun q => insertion B τ (g k) q N) a b u t).sum

private theorem weight_limit {τ : ℝ} (hτ : 0 < τ) (B : Background)
    (g a b u t : ℝ) (k : Kind) :
    Tendsto (fun N => weights k (fun q => insertion B τ g q N) a b u t) atTop
      (𝓝 (weights k (fun q => q^3 + g^2 * index B * q) a b u t)) := by
  unfold weights
  split_ifs <;> repeat' first | apply Tendsto.const_mul | apply Tendsto.add | exact insertion_limit hτ B g _

theorem trace_limit {τ : ℝ} (hτ : 0 < τ) (B : Background)
    (l : List Kind) (g : Kind → ℝ) (a b u t : ℝ) :
    Tendsto (traceAt B τ l g a b u t) atTop (𝓝 (response l g a b u t (index B))) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons k ks ih =>
    exact (weight_limit hτ B (g k) a b u t k).add ih

/-- The external phase is the limit of the regulated phase in a
neighborhood of zero. No cubic polynomial occurs in this test. -/
def Consistency (τ : ℝ) (l : List Kind) (g : Kind → ℝ) (B : Background) :=
  ∀ a b u t, ∃ P : Probe, HigherSpin.Invariant 1 P.w P.p P.q P.e ∧
    ∀ᶠ θ : ℝ in 𝓝 0, Tendsto (fun N => phase (traceAt B τ l g a b u t N) θ)
      atTop (𝓝 (phase (∑ i, P.w i) θ))

theorem from_regulator {τ : ℝ} (hτ : 0 < τ) (B : Background)
    (l : List Kind) (g : Kind → ℝ) (test : Consistency τ l g B)
    (a b u t : ℝ) : response l g a b u t (index B) = 0 := by
  obtain ⟨P,hP,hθ⟩ := test a b u t
  apply defect P _ hP
  filter_upwards [hθ] with θ h
  exact tendsto_nhds_unique h (((trace_limit hτ B l g a b u t).ofReal.const_mul
    Complex.I).mul_const (θ:ℂ)).cexp

structure Gravity (l : List Kind) (g : Kind → ℝ) where
  g₀ : ℝ
  E₀ : ℝ
  E : Kind → ℝ
  k : Kind → ℝ
  angle : Kind → ℝ
  active : g₀ ≠ 0
  positive : 0 < E₀
  energy : ∀ i ∈ l, 0 < E i
  transfer : ∀ i ∈ l, k i ≠ 0
  transverse : ∀ i ∈ l, sin (angle i) ≠ 0
  frames : ∀ i ∈ l, HigherSpin.Invariant 2 (HigherSpin.weights (g i) g₀)
    (HigherSpin.momenta (E i) E₀ (k i) (angle i)) HigherSpin.qUp HigherSpin.pol

/-- Two backgrounds with different chiral indices suffice. No assumption
that all real values of a topological index can be realized is required. -/
theorem cancel {τ : ℝ} (hτ : 0 < τ) {l : List Kind} (hl : Allowed l) {g : Kind → ℝ}
    (G : Gravity l g) {B C : Background} (hne : index B ≠ index C)
    (hB : Consistency τ l g B) (hC : Consistency τ l g C) : Cancel l := by
  have hz (D : Background) (hd : Consistency τ l g D) (a b u t : ℝ) :
      anomaly l a b u t (G.g₀^2 * index D) = 0 := by
    rw [← universal l g G.E G.k G.angle G.positive G.energy G.transfer G.transverse G.frames]
    exact from_regulator hτ D l g hd a b u t
  have hp (a b u t r : ℝ) : anomaly l a b u t r =
      anomaly l a b u t 0 + t*r*gravitySum l := by
    rw [polynomial l hl a b u t r,polynomial l hl a b u t 0]
    ring
  have hg : gravitySum l = 0 := by
    apply (mul_eq_zero.mp (show G.g₀^2 * (index B-index C) * gravitySum l = 0 from ?_)).resolve_left
      (mul_ne_zero (pow_ne_zero 2 G.active) (sub_ne_zero.mpr hne))
    have hb := hz B hB 0 0 0 1
    have hc := hz C hC 0 0 0 1
    rw [hp] at hb hc
    linear_combination hb - hc
  intro a b u t r
  have hb := hz B hB a b u t
  rw [hp,hg,mul_zero,add_zero] at hb ⊢
  exact hb

theorem sums {τ : ℝ} (hτ : 0 < τ) {l : List Kind} (hl : Allowed l) {g : Kind → ℝ}
    (G : Gravity l g) {B C : Background} (hne : index B ≠ index C)
    (hB : Consistency τ l g B) (hC : Consistency τ l g C) : Consistent l :=
  ((cancel_iff l hl).mp (cancel hτ hl G hne hB hC)).2

theorem neutral_matter {τ q e : ℝ} (hτ : 0 < τ) {g : Kind → ℝ}
    (G : Gravity (family q e) g) {B C : Background} (hne : index B ≠ index C)
    (hB : Consistency τ (family q e) g B) (hC : Consistency τ (family q e) g C) :
    q = 2/3 ∧ e = -1 ∧ down q = -1/3 ∧ neutrino e = 0 ∧ proton q = 1 ∧
      neutron q = 0 ∧ hydrogen q e = 0 := by
  have hl : Allowed (family q e) := by
    intro k hk
    simp [family] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp
  have hs := sums hτ hl G hne hB hC
  exact ⟨((charges_forced q e).mp hs).1,((charges_forced q e).mp hs).2,our_world q e hs⟩

end
end FromAxioms.ChiralRegulator
