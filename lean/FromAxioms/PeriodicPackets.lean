import FromAxioms.ModeLimits

/-!
# Sampling and propagating periodic packets

For absolutely summable Fourier coefficients, grid samples are defined
pointwise. Fold each index into the centered residue box of the grid.
The resulting finite Fourier sum agrees exactly with the initial samples.
An intermediate evolution with folded indices and continuum frequencies
separates aliasing from the finite-difference dispersion error.
-/
namespace FromAxioms.PeriodicPackets
open Filter Topology FreeField QuantumField
noncomputable section
variable {d : ℕ} {L : ℝ}

def fold (n : ℕ) (j : Index d) : Index d := fun r =>
  (j r + n) % (2*n+1:ℤ) - n

theorem inside (n : ℕ) (j : Index d) : fold n j ∈ band d n := by
  rw [band,Finset.mem_Icc]
  constructor <;> intro r <;> simp only [fold]
  · have := Int.emod_nonneg (j r + n) (by omega : (2*n+1:ℤ) ≠ 0)
    omega
  · have := Int.emod_lt_of_pos (j r + n) (by omega : 0 < (2*n+1:ℤ))
    omega

theorem unchanged {n : ℕ} {j : Index d} (h : j ∈ band d n) : fold n j = j := by
  rw [band,Finset.mem_Icc] at h
  funext r
  have a := h.1 r
  have b := h.2 r
  simp only at a b
  rw [fold,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

def angle (L : ℝ) (j : Index d) (x : Fin d → ℝ) := ∑ r, momentum L j r * x r

def site (L : ℝ) (n : ℕ) (b : Index d) := fun r => mesh L n * b r

theorem sample_phase (hl : 0 < L) (n : ℕ) (j b : Index d) :
    phase (angle L j (site L n b)) = phase (angle L (fold n j) (site L n b)) := by
  let k := fun r => (j r+n)/(2*n+1:ℤ)
  have id (r) : (j r:ℝ) = fold n j r + (2*(n:ℝ)+1)*k r := by
    have e : j r = fold n j r + (2*n+1:ℤ)*k r := by
      have := Int.emod_add_mul_ediv (j r+n) (2*n+1)
      unfold fold k
      omega
    exact_mod_cast e
  have e : angle L j (site L n b) = angle L (fold n j) (site L n b) +
      ((∑ r, k r * b r : ℤ):ℝ)*(2*Real.pi) := by
    simp only [angle,site,mesh,momentum,Int.cast_sum,Int.cast_mul,Finset.sum_mul,
      ← Finset.sum_add_distrib,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [id r]
    field_simp
  rw [e,phase_add]
  have z (x : ℤ) : phase ((x:ℝ)*(2*Real.pi)) = 1 := by
    simpa [phase,mul_assoc] using Complex.exp_int_mul_two_pi_mul_I x
  rw [z,mul_one]

theorem phase_le (u v : ℝ) : ‖phase u - phase v‖ ≤ |u-v| := by
  have h (x : ℝ) : HasDerivAt phase ((1:ℂ)*Complex.I*phase x) x := by
    simpa using! phase_derivative (hasDerivAt_id' x)
  simpa using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := phase) (f' := fun x => (1:ℂ)*Complex.I*phase x) (C := 1)
    (fun x _ => (h x).hasDerivWithinAt) (fun x _ => by simp [norm_phase])
    (Set.mem_univ v) (Set.mem_univ u)

def cubic (p : Fin d → ℝ) := ∑ r, |p r|^3

/-- A mass-independent bound, including the massless zero mode. -/
theorem mismatch (m : ℝ) (p : Fin d → ℝ) {a : ℝ} (ha : a ≠ 0) :
    |freq m p - freq m (grid p a)| ≤ a^2/12 * cubic p := by
  let A := freq m p
  let B := freq m (grid p a)
  have x : A^2 = m^2 + ∑ r, p r ^ 2 := Real.sq_sqrt (by positivity)
  have y : B^2 = m^2 + ∑ r, (grid p a r)^2 := Real.sq_sqrt (by positivity)
  have xp : 0 ≤ A := Real.sqrt_nonneg _
  have yp : 0 ≤ B := Real.sqrt_nonneg _
  have less : B ≤ A := by
    have b : ∑ r, (grid p a r)^2 ≤ ∑ r, p r ^ 2 := Finset.sum_le_sum fun r _ =>
      by simpa [grid] using (continuum_error 0 (p r) a ha).1
    nlinarith
  have non : 0 ≤ cubic p := Finset.sum_nonneg fun _ _ => by positivity
  change |A-B| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr less)]
  by_cases z : A = 0
  · exact le_trans (by linarith : A-B ≤ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < A+B by positivity)
  rw [show (A+B)*(A-B) = A^2-B^2 by ring,x,y,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,cubic,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have b : |p r| ≤ A+B := by
    have c : (p r)^2 ≤ ∑ i, p i ^ 2 := Finset.single_le_sum
      (f := fun i => p i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    nlinarith [sq_abs (p r),abs_nonneg (p r)]
  calc
    _ ≤ (p r)^4 * a^2 / 12 := by simpa [grid] using (continuum_error 0 (p r) a ha).2
    _ = |p r| * (a^2/12 * |p r|^3) := by
      rw [← Even.pow_abs (by decide : Even 4) (p r)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)

def synth (f : Index d → ℂ) (v : Index d → ℝ) := ∑' j, f j * phase (v j)

def exactPhase (L m t : ℝ) (x : Fin d → ℝ) (j : Index d) :=
  angle L j x - t * freq m (momentum L j)

def gridPhase (L m t : ℝ) (x : Fin d → ℝ) (n : ℕ) (j : Index d) :=
  angle L j x - t * freq m (grid (momentum L j) (mesh L n))

def sampled (f : Index d → ℂ) (n : ℕ) (k : Index d) :=
  ∑' j, if k = fold n j then f j else 0

def evolve (f : Index d → ℂ) (L m : ℝ) (n : ℕ) (t : ℝ) (x : Fin d → ℝ) :=
  ∑ k ∈ band d n, sampled f n k * phase (gridPhase L m t x n k)

variable {f : Index d → ℂ}

theorem unfolded (hf : Summable f) (L m t : ℝ) (x : Fin d → ℝ) (n : ℕ) :
    evolve f L m n t x = synth f (gridPhase L m t x n ∘ fold n) := by
  let c := fun k j => if k = fold n j then f j else 0
  let w := fun k => phase (gridPhase L m t x n k)
  have cs (k) : Summable (c k) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      unfold c; split <;> simp) hf.norm
  have eq (k) : sampled f n k * w k = ∑' j, c k j * w k :=
    ((cs k).tsum_mul_right _).symm
  change (∑ k ∈ band d n, sampled f n k * w k) = _
  simp_rw [eq]
  rw [← Summable.tsum_finsetSum (f := fun k j => c k j * w k)
    (fun k _ => (cs k).mul_right _)]
  apply tsum_congr
  intro j
  simp [c,ite_mul,inside,w]

/-- The finite packet is an interpolant of the original point samples. -/
theorem at_sites (hf : Summable f) (hl : 0 < L) (m : ℝ) (n : ℕ) (b : Index d) :
    evolve f L m n 0 (site L n b) = synth f (exactPhase L m 0 (site L n b)) := by
  rw [unfolded hf]
  apply tsum_congr
  intro j
  simp only [Function.comp_apply,gridPhase,exactPhase,zero_mul,sub_zero]
  rw [sample_phase hl n j b]

def tail (f : Index d → ℂ) (B : Finset (Index d)) :=
  (∑' j, ‖f j‖) - ∑ j ∈ B, ‖f j‖

theorem compare (hf : Summable f) (B : Finset (Index d)) (v w : Index d → ℝ) :
    ‖synth f v - synth f w‖ ≤ 2 * tail f B + ∑ j ∈ B, ‖f j‖ * |v j - w j| := by
  let a := fun j => f j * phase (v j) - f j * phase (w j)
  have sm (r : Index d → ℝ) : Summable (fun j => f j * phase (r j)) := by
    apply Summable.of_norm
    simpa [norm_mul,norm_phase] using hf.norm
  have sa : Summable (fun j => ‖a j‖) := ((sm v).sub (sm w)).norm
  have top (j) : ‖a j‖ ≤ 2 * ‖f j‖ := by
    simpa [norm_mul,norm_phase,two_mul] using norm_sub_le (f j * phase (v j)) (f j * phase (w j))
  have bound := ((hf.norm.mul_left 2).sub sa).sum_le_tsum B (fun j _ => sub_nonneg.mpr (top j))
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,
    (hf.norm.mul_left 2).tsum_sub sa,hf.norm.tsum_mul_left] at bound
  have within : ∑ j ∈ B, ‖a j‖ ≤ ∑ j ∈ B, ‖f j‖ * |v j - w j| :=
    Finset.sum_le_sum fun j _ => by
      rw [show a j = f j * (phase (v j)-phase (w j)) by rw [mul_sub],norm_mul]
      exact mul_le_mul_of_nonneg_left (phase_le _ _) (norm_nonneg _)
  rw [synth,synth,← (sm v).tsum_sub (sm w)]
  apply (norm_tsum_le_tsum_norm sa).trans
  unfold tail
  linarith

/-- The Fourier mass outside the Nyquist box controls aliasing. -/
theorem sampling (hf : Summable f) (L m t : ℝ) (x : Fin d → ℝ) (n : ℕ) :
    ‖synth f (exactPhase L m t x ∘ fold n) - synth f (exactPhase L m t x)‖ ≤
      2 * tail f (band d n) := by
  have z : ∑ j ∈ band d n, ‖f j‖ *
      |(exactPhase L m t x ∘ fold n) j - exactPhase L m t x j| = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [unchanged hj]
  simpa only [z,add_zero] using compare hf (band d n)
    (exactPhase L m t x ∘ fold n) (exactPhase L m t x)

def weight (f : Index d → ℂ) (L : ℝ) (B : Finset (Index d)) :=
  ∑ j ∈ B, ‖f j‖ * cubic (momentum L j)

/-- On any specified resolved band the phase error is quadratic in the
mesh, uniformly in position. The outside contribution needs no derivative. -/
theorem dispersion (hf : Summable f) (hl : 0 < L) (m t : ℝ) (x : Fin d → ℝ)
    {n : ℕ} {B : Finset (Index d)} (hb : B ⊆ band d n) :
    ‖evolve f L m n t x - synth f (exactPhase L m t x ∘ fold n)‖ ≤
      2 * tail f B + |t| * (mesh L n ^ 2/12) * weight f L B := by
  rw [unfolded hf]
  apply (compare hf B _ _).trans
  apply add_le_add_right
  rw [weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [Function.comp_apply,unchanged (hb hj),gridPhase,exactPhase,sub_sub_sub_cancel_left,
    ← mul_sub, abs_mul]
  have b := mismatch m (momentum L j) (a := mesh L n) (by unfold mesh; positivity)
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (abs_nonneg t)) (norm_nonneg (f j))
    using 1
  ring

theorem tail_limit (hf : Summable f) : Tendsto (fun n => tail f (band d n)) atTop (𝓝 0) := by
  have mono : Monotone (band d) := by
    intro a b hab j hj
    rw [band,Finset.mem_Icc] at hj ⊢
    constructor
    · exact fun i => (neg_le_neg (Int.ofNat_le.mpr hab)).trans (hj.1 i)
    · exact fun i => (hj.2 i).trans (Int.ofNat_le.mpr hab)
  have lim := tendsto_atTop_finset_of_monotone mono (fun j => (band_exhausts j).exists)
  have s : Tendsto (fun n => ∑ j ∈ band d n, ‖f j‖) atTop (𝓝 (∑' j, ‖f j‖)) :=
    hf.norm.hasSum.comp lim
  simpa [tail] using s.const_sub (∑' j, ‖f j‖)

theorem uniform (hf : Summable f) (hl : 0 < L) (m T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ T → ∀ x : Fin d → ℝ,
      ‖evolve f L m n t x - synth f (exactPhase L m t x)‖ < ε := by
  obtain ⟨b,hb⟩ := ((tail_limit hf).eventually_lt_const
    (show 0 < ε/8 by positivity)).exists
  let B := band d b
  have hsub : ∀ᶠ n in atTop, B ⊆ band d n :=
    (B.eventually_all).mpr fun j _ => band_exhausts j
  have hz := tendsto_nhdsWithin_iff.mp (mesh_shrinks hl) |>.1
  have hm : Tendsto (fun n => T * (mesh L n ^ 2/12) * weight f L B) atTop (𝓝 0) := by
    simpa using! (((hz.pow 2).div_const 12).const_mul T).mul_const (weight f L B)
  filter_upwards [hsub,hm.eventually_lt_const (show 0 < ε/2 by positivity),
    (tail_limit hf).eventually_lt_const (show 0 < ε/8 by positivity)] with n hs hn ht
  intro t h x
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
    (synth f (exactPhase L m t x ∘ fold n)) _)
  refine lt_of_le_of_lt (add_le_add (dispersion hf hl m t x hs) (sampling hf L m t x n)) ?_
  have hw : 0 ≤ weight f L B := Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  have bn := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ mesh L n ^ 2/12)) hw
  change tail f B < ε/8 at hb
  linarith

end
end FromAxioms.PeriodicPackets
