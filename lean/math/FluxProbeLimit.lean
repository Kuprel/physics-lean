import math.FluxLocalIntegral
import math.FluxRadialLimit

/-!
# Signed response of a quantized translating hole

The only large-rank parameter entering this derivation is the
limiting polynomial degree per flux quantum. The calculation uses
no transition amplitude from a matrix theory.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Filter Topology

def profile (q : ℕ) (b Y : ℝ) : ℂ :=
  weightLimit (q+2) b Y * (-(-1:ℂ)^q * (Real.sqrt (b^q/q):ℂ))

variable {J K : ℕ → ℕ} {N q : ℕ} {b Y : ℝ}

theorem product_limit (e : Tendsto (fun N => (J N:ℝ)/N) atTop (𝓝 b)) (q : ℕ) :
    Tendsto (fun N => ((J N+1).ascFactorial q:ℝ) / (N:ℝ)^q) atTop (𝓝 (b^q)) := by
  induction q with
  | zero => simp
  | succ r ih =>
    have t := ih.mul (shift_limit e (1+r))
    rw [← pow_succ] at t
    apply t.congr'
    filter_upwards with N
    rw [Nat.ascFactorial_succ,Nat.cast_mul,pow_succ,div_mul_div_comm,
      Nat.add_assoc,mul_comm ((J N+(1+r):ℕ):ℝ)]

theorem step_exact (hn : 0 < N) (k q : ℕ) :
    orbitStep N k q = (((N-k+1).ascFactorial q:ℝ) / (N:ℝ)^q / q) *
      (share N (N-k+q) / share N (N-k)) := by
  have b := mass_pos hn (N-k)
  have u := Husimi.massAt_pos (N-k)
  have t : 0 < ((N-k+1).ascFactorial q:ℝ) := by positivity
  rw [orbitStep,share,share,mass_ladder]
  field_simp

theorem step_limit (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => ((N-K N:ℕ):ℝ)/N) atTop (𝓝 b)) (q : ℕ) :
    Tendsto (fun N => orbitStep N (K N) q) atTop (𝓝 (b^q/q)) := by
  have v := (share_limit b₀ b₁ (shift_limit e q)).div (share_limit b₀ b₁ e) one_ne_zero
  have t := ((product_limit e q).div_const (q:ℝ)).mul v
  rw [div_one,mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (step_exact hn _ _).symm

theorem focus_limit (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => ((N-K N:ℕ):ℝ)/N) atTop (𝓝 b))
    (h : ∀ᶠ N in atTop, K N ≤ N) (d : ∀ᶠ N in atTop, q ≤ K N) (hy : 0 < Y) :
    Tendsto (fun N => focus N (K N) q Y) atTop (𝓝 (profile q b Y)) := by
  have a := (Complex.continuous_ofReal.tendsto _).comp
    (radial_limit b₀ b₁ (shift_limit e q) (q+2) hy)
  have s := (Complex.continuous_ofReal.tendsto _).comp (step_limit b₀ b₁ e q).sqrt
  apply (a.mul (s.const_mul (-(-1:ℂ)^q))).congr'
  filter_upwards [eventually_gt_atTop 0,h,d] with N hn hk hd
  exact (focus_eq hn hk hd Y).symm

theorem probe_limit (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => ((N-K N:ℕ):ℝ)/N) atTop (𝓝 b))
    (h : ∀ᶠ N in atTop, K N ≤ N) (d : ∀ᶠ N in atTop, q ≤ K N)
    (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => probe N (K N) q Y) atTop (𝓝 (profile q b Y)) := by
  simpa only [zero_add,sub_add_cancel] using (focus_error K u hy).add
    (focus_limit b₀ b₁ e h d hy)

end
end Theory.Droplet.Flux.Position
