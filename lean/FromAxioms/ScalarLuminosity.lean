import FromAxioms.RadialFlux

/-!
# Scalar luminosity from outgoing packets

In a frequency bin [b,b+δ] use the inner product with measure dω/δ.
The time-translated Fourier basis has spacing 2π/δ. For a stationary
spherical outgoing field the one-particle energy density is the multiplier
ℏω N_l(ω), independent of the magnetic index. Count packets over a finite
time, then remove the frequency and angular cutoffs. No Planck spectrum
or special choice of bin width is needed.
-/
namespace FromAxioms.ScalarLuminosity
open Filter Topology MeasureTheory QuantumField
noncomputable section

def spacing (δ : ℝ) := 2 * Real.pi / δ
def packet (δ b : ℝ) (n : ℤ) (ω : ℝ) := phase (n * spacing δ * (ω-b))

open Complex in
private theorem orthogonal {δ : ℝ} (hd : 0 < δ) (b : ℝ) {n : ℤ} (hn : n ≠ 0) :
    (∫ ω in b..b+δ, packet δ b n ω) = 0 := by
  let c : ℝ := n * spacing δ
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hn)
    (by unfold spacing; positivity)
  have h : ∀ ω, HasDerivAt (packet δ b n) (c * I * packet δ b n ω) ω := by
    intro ω
    simpa [packet,c] using! phase_derivative (((hasDerivAt_id' ω).sub_const b).const_mul c)
  have g : Continuous (packet δ b n) :=
    continuous_iff_continuousAt.mpr (fun ω => (h ω).continuousAt)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := b+δ)
    (fun ω _ => h ω) ((continuous_const.mul g).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  have he : packet δ b n (b+δ) = 1 := by
    unfold packet phase spacing
    rw [add_sub_cancel_left, mul_assoc, div_mul_cancel₀ _ hd.ne']
    push_cast
    rw [mul_assoc, exp_int_mul_two_pi_mul_I]
  rw [he,show packet δ b n b = 1 by simp [packet,phase],sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (by simp [hc,I_ne_zero])

theorem orthonormal {δ : ℝ} (hd : 0 < δ) (b : ℝ) (m n : ℤ) :
    (∫ ω in b..b+δ, packet δ b m ω * star (packet δ b n ω)) / (δ:ℂ) =
      if m = n then 1 else 0 := by
  have he : (fun ω => packet δ b m ω * star (packet δ b n ω)) =
      packet δ b (m-n) := by
    funext ω
    simp [packet,phase,← Complex.exp_conj,← Complex.exp_add]
    congr 1
    ring
  rw [he]
  split
  next he =>
    subst n
    rw [sub_self,show packet δ b 0 = fun _ => 1 by funext x; simp [packet,phase]]
    simp [Complex.real_smul,hd.ne']
  next he => rw [orthogonal hd b (sub_ne_zero.mpr he),zero_div]


def energy (ℏ : ℝ) (N : ℕ → ℝ → ℝ) (l : ℕ) (ω : ℝ) : ℝ := ℏ * ω * N l ω

def rate (δ : ℝ) (t : ℕ) (E : ℝ → ℝ) (b : ℝ) : ℝ :=
  (∑ n ∈ Finset.range t,
    (∫ ω in b..b+δ, E ω * ‖packet δ b n ω‖^2) / δ) / (t * spacing δ)

theorem per_bin {δ : ℝ} (hd : 0 < δ) {t : ℕ} (ht : 0 < t) (E : ℝ → ℝ) (b : ℝ) :
    rate δ t E b = (∫ ω in b..b+δ, E ω) / (2 * Real.pi) := by
  simp [rate,packet,norm_phase,spacing]
  field_simp

variable {δ ℏ : ℝ} {t : ℕ} {N : ℕ → ℝ → ℝ}

def band (δ : ℝ) (t : ℕ) (ℏ : ℝ) (N : ℕ → ℝ → ℝ) (l k : ℕ) : ℝ :=
  ∑ _ ∈ Finset.Icc (-(l:ℤ)) l, ∑ j ∈ Finset.range k, rate δ t (energy ℏ N l) (j*δ)

def power (ℏ : ℝ) (N : ℕ → ℝ → ℝ) (l : ℕ) : ℝ :=
  (2*l+1) * (∫ ω in Set.Ioi (0:ℝ), energy ℏ N l ω) / (2 * Real.pi)

theorem frequency_sum (hd : 0 < δ) (ht : 0 < t) (l : ℕ)
    (hi : IntegrableOn (energy ℏ N l) (Set.Ioi 0)) :
    Tendsto (band δ t ℏ N l) atTop (𝓝 (power ℏ N l)) := by
  let b := fun j : ℕ => (j:ℝ)*δ
  have hi' (j : ℕ) : IntervalIntegrable (energy ℏ N l) volume (b j) (b (j+1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by simp [b,add_mul,hd.le] : b j ≤ b (j+1))).2
    exact hi.mono_set (fun ω hω => lt_of_le_of_lt (by unfold b; positivity) hω.1)
  have hb : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi hb
  refine ((h.const_mul (2*(l:ℝ)+1)).div_const (2*Real.pi)).congr' ?_
  filter_upwards with k
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := b) (n := k)
    (fun j _ => hi' j)
  have hc : (Finset.Icc (-(l:ℤ)) l).card = 2*l+1 := by rw [Int.card_Icc]; omega
  simp only [b,Nat.cast_zero,zero_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hs
  simp only [band,per_bin hd ht,Finset.sum_const,hc,nsmul_eq_mul,← Finset.sum_div,hs,b]
  push_cast
  ring

/-- The second limit sums spherical harmonics. Each magnetic index was
counted separately, and the energy was divided by elapsed time in rate. -/
theorem luminosity (hd : 0 < δ) (ht : 0 < t)
    (hi : ∀ l, IntegrableOn (energy ℏ N l) (Set.Ioi 0))
    (hs : Summable (power ℏ N)) :
    (∀ L : ℕ, Tendsto (fun k => ∑ l ∈ Finset.range L, band δ t ℏ N l k) atTop
      (𝓝 (∑ l ∈ Finset.range L, power ℏ N l))) ∧
    Tendsto (fun L => ∑ l ∈ Finset.range L, power ℏ N l) atTop
      (𝓝 (∑' l : ℕ, (2*l+1) * (∫ ω in Set.Ioi (0:ℝ), ℏ*ω*N l ω) / (2*Real.pi))) := by
  exact ⟨fun L => tendsto_finsetSum _ (fun l _ => frequency_sum hd ht l (hi l)),
    hs.hasSum.tendsto_sum_nat⟩


end
end FromAxioms.ScalarLuminosity
