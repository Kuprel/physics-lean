import FromAxioms.Gauge
import FromAxioms.Soft

/-!
# External-leg poles in a soft tree amplitude

Take the extra momentum to be t q with t tending to zero from above.
For fixed hard momenta we keep all internal lines away from their poles.
The reduced hard graphs may vary differentiably with t. We retain their
first-order variation and prove a finite limit for the entire remainder.

The metric has signature −+++. The statements use stripped amplitudes
and all coupling constants include the vertex normalization. A sign
parameter +1 or −1 distinguishes outgoing from incoming lines.
-/
namespace FromAxioms.TreePoles

open HigherSpin Filter Topology
noncomputable section

abbrev V := Fin 4 → ℂ

variable {ι : Type*} [Fintype ι]

def shifted (p q : V) (s : ℂ) (t : ℝ) := p + (s * t) • q

def inversePropagator (p q : V) (s m : ℂ) (t : ℝ) :=
  mink (shifted p q s t) (shifted p q s t) + m ^ 2

structure Kinematics (p : ι → V) (q : V) (s m : ι → ℂ) : Prop where
  null : mink q q = 0
  shell : ∀ i, mink (p i) (p i) + m i ^ 2 = 0
  sign : ∀ i, s i = 1 ∨ s i = -1
  away : ∀ i, mink (p i) q ≠ 0

variable {p : ι → V} {q e : V} {s m : ι → ℂ}

omit [Fintype ι] in
theorem pole (k : Kinematics p q s m) (i : ι) (t : ℝ) :
    inversePropagator (p i) q (s i) (m i) t = 2 * s i * mink (p i) q * t := by
  have hn := k.null
  have hm := k.shell i
  simp only [inversePropagator, shifted, mink, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hn hm ⊢
  linear_combination hm + (s i * (t : ℂ)) ^ 2 * hn

/-- The internal graphs have continuous numerators and a finite number of
propagators, all off shell at the hard point. -/
theorem internal {G L : Type*} [Fintype G] [Fintype L]
    (a : G → ℝ → ℂ) (d : G → L → ℝ → ℂ)
    (ha : ∀ i, ContinuousAt (a i) 0)
    (hd : ∀ i j, ContinuousAt (d i j) 0) (off : ∀ i j, d i j 0 ≠ 0) :
    ContinuousAt (fun t => ∑ i, a i t / ∏ j, d i j t) 0 := by
  exact tendsto_finsetSum _ fun i _ => (ha i).tendsto.div
    (tendsto_finsetProd _ fun j _ => (hd i j).tendsto) (Finset.prod_ne_zero_iff.mpr fun j _ => off i j)

def tree (p : ι → V) (q : V) (s m : ι → ℂ)
    (N : ι → ℝ → ℂ) (R : ℝ → ℂ) (t : ℝ) : ℂ :=
  R t + ∑ i, N i t / inversePropagator (p i) q (s i) (m i) t

def reduced (p : ι → V) (q : V) (s : ι → ℂ) (N : ι → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ i, N i t / (2 * s i * mink (p i) q)

theorem split (k : Kinematics p q s m) (N : ι → ℝ → ℂ) (R : ℝ → ℂ) (t : ℝ) :
    tree p q s m N R t = R t + reduced p q s N t / t := by
  simp only [tree, reduced, Finset.sum_div, pole k, div_mul_eq_div_div]

/-- Besides the pole coefficient we record the finite subleading limit. -/
def Expansion (A : ℝ → ℂ) (c : ℂ) : Prop :=
  Tendsto (fun t : ℝ => (t : ℂ) * A t) (𝓝[>] 0) (𝓝 c) ∧
    ∃ d, Tendsto (fun t : ℝ => A t - c / t) (𝓝[>] 0) (𝓝 d)

theorem Expansion.bounded {A : ℝ → ℂ} {c : ℂ} (h : Expansion A c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A t - c / t‖ ≤ C := by
  obtain ⟨d, hd⟩ := h.2
  exact ⟨‖d‖ + 1, by positivity,
    (hd.norm.eventually_lt_const (lt_add_one _)).mono fun _ ht => ht.le⟩

theorem isolate (k : Kinematics p q s m) (N : ι → ℝ → ℂ) (R : ℝ → ℂ)
    (hd : ∀ i, DifferentiableAt ℝ (N i) 0) (hr : ContinuousAt R 0) :
    Expansion (tree p q s m N R) (reduced p q s N 0) := by
  let g := reduced p q s N
  have hg : DifferentiableAt ℝ g 0 :=
    DifferentiableAt.fun_sum fun i _ => (hd i).div_const _
  have hR := hr.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  constructor
  · have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h := (ht.mul hR).add (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_mul, zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < t from ht').ne'
    rw [split k, mul_add, mul_div_cancel₀ _ hn]
  · refine ⟨R 0 + deriv g 0, ?_⟩
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hg.hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE _)
    apply (hR.add hs).congr'
    filter_upwards with t
    rw [split k, zero_add, Complex.real_smul, Complex.ofReal_inv]
    unfold g
    ring

/-- Factorization concerns the individual numerators at zero, before
division by the propagators or summation over legs. -/
def Residues (j : ℕ) (w : ι → ℂ) (p : ι → V) (e : V) (s : ι → ℂ)
    (N : ι → ℝ → ℂ) (H : ℂ) : Prop :=
  ∀ i, N i 0 = 2 * s i * w i * mink (p i) e ^ j * H

theorem leading (k : Kinematics p q s m) {j : ℕ} {w : ι → ℂ} {H : ℂ}
    {N : ι → ℝ → ℂ} {R : ℝ → ℂ}
    (hd : ∀ i, DifferentiableAt ℝ (N i) 0) (hr : ContinuousAt R 0)
    (hv : Residues j w p e s N H) :
    Expansion (tree p q s m N R) (soft j w p q e * H) := by
  have h : reduced p q s N 0 = soft j w p q e * H := by
    rw [reduced, soft, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i]
    have hq := k.away i
    rcases k.sign i with hi | hi <;> rw [hi] <;> field_simp
  rw [← h]
  exact isolate k N R hd hr

/-- A uniform estimate whenever the hard data have uniform bounds.
δ controls the distance from a collinear pole, L controls the variation
of each numerator and C bounds the regular diagrams. -/
theorem error_bound (k : Kinematics p q s m) {N : ι → ℝ → ℂ} {R : ℝ → ℂ}
    {δ C : ℝ} {L : ι → ℝ} (hδ : 0 < δ) (sep : ∀ i, δ ≤ ‖mink (p i) q‖)
    (t : ℝ) (ht : 0 < t) (reg : ‖R t‖ ≤ C)
    (rate : ∀ i, ‖N i t - N i 0‖ ≤ L i * t) :
    ‖tree p q s m N R t - reduced p q s N 0 / t‖ ≤ C + ∑ i, L i / (2 * δ) := by
  rw [split k, add_sub_assoc, ← sub_div, reduced, reduced, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine (norm_add_le _ _).trans (add_le_add reg ((norm_sum_le _ _).trans ?_))
  apply Finset.sum_le_sum
  intro i _
  have hs : ‖s i‖ = 1 := by rcases k.sign i with h | h <;> simp [h]
  rw [← sub_div, norm_div, norm_div, norm_mul, norm_mul, hs, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hp := hδ.trans_le (sep i)
  have hL : 0 ≤ L i := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (rate i)) ht
  calc
    _ ≤ L i * t / (2 * δ) / t := by
      gcongr
      · exact rate i
      · exact sep i
    _ = _ := by field_simp

/-- The scalar QED current contracted with the polarization. -/
def current (p r e : V) := mink p e + mink r e

/-- Minimal scalar stress with the trace term, contracted with e ⊗ e. -/
def stress (p r e : V) (m : ℂ) :=
  2 * mink p e * mink r e - mink e e * (mink p r + m ^ 2)

theorem transverse (p : V) (s : ℂ) (t : ℝ) (he : mink q e = 0) :
    mink (shifted p q s t) e = mink p e := by
  simp only [mink, shifted, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he ⊢
  linear_combination s * (t : ℂ) * he

variable {g : ι → ℂ} {hard : ι → ℝ → ℂ} {H : ℂ} {R : ℝ → ℂ}

/-- Photon pole from the two scalar momenta at the vertex. The incoming
sign is supplied by the propagator. -/
theorem photon (k : Kinematics p q s m) (he : mink q e = 0)
    (hd : ∀ i, DifferentiableAt ℝ (hard i) 0) (hh : ∀ i, hard i 0 = H)
    (hr : ContinuousAt R 0) :
    Expansion (tree p q s m
      (fun i t => g i * current (p i) (shifted (p i) q (s i) t) e * hard i t) R)
      (soft 1 (fun i => s i * g i) p q e * H) := by
  simp only [current, transverse _ _ _ he]
  apply leading k (fun i => (hd i).const_mul _) hr
  intro i
  simp only [hh]
  rcases k.sign i with h | h <;> rw [h] <;> ring

/-- Graviton pole for either helicity in a transverse, traceless
factorized polarization. -/
theorem graviton (k : Kinematics p q s m) (he : mink q e = 0) (ht : mink e e = 0)
    (hd : ∀ i, DifferentiableAt ℝ (hard i) 0) (hh : ∀ i, hard i 0 = H)
    (hr : ContinuousAt R 0) :
    Expansion (tree p q s m
      (fun i t => g i * stress (p i) (shifted (p i) q (s i) t) e (m i) * hard i t) R)
      (soft 2 (fun i => s i * g i) p q e * H) := by
  simp only [stress, transverse _ _ _ he, ht, zero_mul, sub_zero]
  apply leading k (fun i => (hd i).const_mul _) hr
  intro i
  simp only [hh]
  rcases k.sign i with h | h <;> rw [h] <;> ring

/-- The invariant-amplitude hypothesis is on the full scattering process,
with the soft momentum along the positive third axis. The hard momenta
are transformed together by null rotations fixing this axis. -/
def frame (p : ι → V) (a b : ℝ) (i : ι) : V :=
  Gauge.act (Gauge.shiftFrame a b) (p i)

structure Scattering (j : ℕ) (w : ι → ℂ) (p : ι → V)
    (H : ℂ) (A : ℝ → ℝ → ℝ → ℂ) : Prop where
  hard : H ≠ 0
  lorentz : ∀ a b, ∀ᶠ t in 𝓝[>] (0 : ℝ), A a b t = A 0 0 t
  factorizes : ∀ a b, ∃ (s m : ι → ℂ) (N : ι → ℝ → ℂ) (R : ℝ → ℂ),
    Kinematics (frame p a b) qUp s m ∧
    (∀ i, DifferentiableAt ℝ (N i) 0) ∧ ContinuousAt R 0 ∧
    Residues j w (frame p a b) pol s N H ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), A a b t = tree (frame p a b) qUp s m N R t)

variable {j : ℕ} {w : ι → ℂ} {A : ℝ → ℝ → ℝ → ℂ}

omit [Fintype ι] in
theorem frame_zero (p : ι → V) : frame p 0 0 = p := by
  funext i
  simp only [frame, Gauge.shiftFrame_zero, Gauge.act_one]

/-- Isolate the poles *after* transforming the full process. The regular
terms need not be separately invariant. -/
theorem invariant (h : Scattering j w p H A) : Invariant j w p qUp pol := by
  have lim (a b : ℝ) : Tendsto (fun t : ℝ => (t : ℂ) * A a b t) (𝓝[>] 0)
      (𝓝 (soft j w (frame p a b) qUp pol * H)) := by
    obtain ⟨s,m,N,R,k,hd,hr,hv,eq⟩ := h.factorizes a b
    apply (leading k hd hr hv).1.congr'
    filter_upwards [eq] with t ht
    rw [ht]
  apply (Gauge.soft_frame_invariance_at_iff j w p).mp
  intro a b
  apply mul_right_cancel₀ h.hard
  have he := tendsto_nhds_unique_of_eventuallyEq (lim a b) (lim 0 0)
    (show (fun t : ℝ => (t : ℂ) * A a b t) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => (t : ℂ) * A 0 0 t) from by
        filter_upwards [h.lorentz a b] with t ht; rw [ht])
  rw [frame_zero] at he
  exact he

/-- All mixed moments of degree j−1 vanish, for any number of hard legs. -/
theorem constraints (h : Scattering j w p H A) (r d : ℕ) (hdegree : r + d + 1 = j) :
    ∑ i, w i * mink (p i) pol ^ r * mink (p i) qUp ^ d = 0 := by
  obtain ⟨s,m,_,_,k,_⟩ := h.factorizes 0 0
  rw [frame_zero] at k
  exact (invariant_iff_exponents _ _ _ _ _ k.away).mp (invariant h) r d hdegree

/-- A single nonforward, nonbackward elastic channel with a nonvanishing
hard amplitude rules out both species' nonzero leading couplings.
Higher-derivative couplings with no leading pole remain possible. -/
theorem obstruction {Ea Eb k θ : ℝ} {ga gb : ℂ}
    (h : Scattering j (weights ga gb) (momenta Ea Eb k θ) H A)
    (hj : 3 ≤ j) (ha : 0 < Ea) (hb : 0 < Eb) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) :
    ga = 0 ∧ gb = 0 :=
  (no_force_of_spin_three_or_more Ea Eb k θ ga gb ha hb hk hθ j hj).mp (invariant h)

/-- Each species need only participate in one such deflecting channel. -/
theorem no_long_range {S : Type*} (g : S → ℂ) (hj : 3 ≤ j)
    (channels : ∀ a, ∃ b Ea Eb k θ H A,
      0 < Ea ∧ 0 < Eb ∧ k ≠ 0 ∧ Real.sin θ ≠ 0 ∧
      Scattering j (weights (g a) (g b)) (momenta Ea Eb k θ) H A) :
    ∀ a, g a = 0 := by
  intro a
  obtain ⟨b,Ea,Eb,k,θ,H,A,ha,hb,hk,hθ,h⟩ := channels a
  exact (obstruction h hj ha hb hk hθ).1

end
end FromAxioms.TreePoles
