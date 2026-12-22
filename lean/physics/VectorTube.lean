import math.VectorTube
import physics.TubeGrowth

/-!
# Uniform continuation of vector-valued cutoff families

The constants recording the norm bound and the rate on the imaginary
axes are explicit parameters. This allows the same polynomial bound
throughout bounded sets of spatial profiles. The three-lines argument
applies to Banach-valued functions.
-/
namespace Theory.VectorTube
open Complex Complex.HadamardThreeLines Filter Topology Metric
open HeatWords (domain)
open TwoTimeLimit (height height_pos height_ge ray sector reaches left_edge below)
open TubeGrowth (cost ratio series)
noncomputable section

variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {F : ℕ → (ι → ℂ) → E} {G : (ι → ℝ) → E} {r d : ℕ} {B C M : ℝ}

def total (r d : ℕ) (B C M : ℝ) := ∑' j : ℕ, scale r d B C M * 4^d * ratio^j

theorem increments (h : Family F G r d B C M) :
    0 ≤ scale r d B C M ∧ ∀ a : ℝ, 1/2 ≤ a → a < 1 → ∀ n z, inside a z →
      ‖delta F n z‖ * (1-a)^d ≤ scale r d B C M * ratio^n := by
  obtain ⟨c,m,v⟩ := h.rapid
  obtain ⟨b,w⟩ := h.bound
  let P := B*height r + B
  have o : 1 ≤ P := le_trans b (le_add_of_nonneg_left (mul_nonneg
    (zero_le_one.trans b) (height_pos r).le))
  let D := (C+C)*P*(2*M)^d
  have g : 0 ≤ D := by unfold D; positivity
  refine ⟨g,fun a p q n z hz => ?_⟩
  obtain ⟨k,l,u⟩ := TubeGrowth.order p q
  have t := sub_pos.mpr q
  have y := height_pos (r*n)
  have f : 0 ≤ cost M d k := Real.sqrt_nonneg _
  have j : ratio ^ (r*n) ≤ ratio^n := by
    have a : 0 ≤ ratio := by unfold ratio; positivity
    have b : ratio < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    exact pow_le_pow_of_le_one a b.le (by have := h.pos; nlinarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left j g)
  refine le_trans ?_ (TubeGrowth.interpolate_cost (by linarith : 1 ≤ C+C) o m p q l u (r*n))
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine interpolate ((h.analytic _).sub (h.analytic _)) ((h.continuous _).sub
    (h.continuous _)) ?_ ?_ (by linarith) q hz
  · intro x
    have i := w (n+1) x
    rw [show height (r*(n+1)) = height r*height (r*n) by
      rw [Nat.mul_succ,add_comm]; exact pow_add _ _ _] at i
    unfold P
    rw [add_mul,mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add i (w n x))
  intro s hs
  have j := (v k (n+1) s hs).trans (div_le_div_of_nonneg_left (by positivity)
    (pow_pos y k) (pow_le_pow_left₀ y.le (monotone r n) k))
  rw [add_mul,add_div]
  change ‖F (n+1) (axis s) - F n (axis s)‖ ≤ _
  rw [← sub_sub_sub_cancel_right (F (n+1) (axis s)) (F n (axis s)) (G s)]
  exact (norm_sub_le _ _).trans (add_le_add j (v k n s hs))

theorem polynomial (h : Family F G r d B C M) :
    0 ≤ scale r d B C M * 4^d ∧ ∀ n, Bound (delta F n) d (scale r d B C M * 4^d * ratio^n) := by
  obtain ⟨p,b⟩ := increments h
  let L := scale r d B C M
  refine ⟨by positivity,fun n z y hy uy s => ?_⟩
  let R := 1+‖z‖
  have k : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let t := y/(4*R)
  have x : 0 < t := by unfold t; positivity
  have v : t*(4*R) = y := div_mul_cancel₀ _ (by positivity)
  have m : t ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 4*R)).mpr (by linarith)
  have f : ‖z‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have u := b (1-t) (by linarith) (by linarith) n z
    (fun i => TubeGrowth.angle x ((norm_le_pi_norm z i).trans f)
      (by linarith only [hy,s i]) (v.le.trans (s i)))
  rw [sub_sub_cancel] at u
  rw [← v,mul_pow,← mul_assoc,mul_right_comm L,mul_assoc (L*ratio^n),← mul_pow]
  exact mul_le_mul_of_nonneg_right u (by positivity)

theorem neighborhood (h : Family F G r d B C M) {z : ι → ℂ} (p : z ∈ domain ι) :
    ∃ D : ℝ, ∀ᶠ w in 𝓝 z, w ∈ domain ι ∧ ∀ n, ‖delta F n w‖ ≤ D*ratio^n := by
  obtain ⟨y,a,b,c⟩ := depth p
  obtain ⟨t,k⟩ := polynomial h
  let D := scale r d B C M * 4^d
  have dpos : 0 ≤ D := t
  have f : ∀ᶠ w in 𝓝 z, ∀ i, y < -(w i).im :=
    eventually_all.mpr fun i => ((continuous_im.comp (continuous_apply i)).neg.tendsto z
      ).eventually_const_lt (c i)
  refine ⟨D*(1+(‖z‖+1))^d / y^d,?_⟩
  filter_upwards [open_domain.mem_nhds p,f,(continuous_norm.tendsto z).eventually_lt_const
    (show ‖z‖ < ‖z‖+1 by linarith)] with w hw q j
  refine ⟨hw,fun n => ?_⟩
  rw [div_mul_eq_mul_div,mul_right_comm D]
  apply (le_div_iff₀ (by positivity)).mpr
  exact (k n w y a b (fun i => (q i).le)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) d) (by unfold ratio; positivity))

variable [CompleteSpace E]

theorem converges (h : Family F G r d B C M) {z : ι → ℂ} (hz : z ∈ domain ι) :
    Tendsto (fun n => F n z) atTop (𝓝 (value F z)) := by
  obtain ⟨D,u⟩ := neighborhood h hz
  have k : Summable fun n => delta F n z :=
    (series.mul_left D).of_norm_bounded fun n => u.self_of_nhds.2 n
  refine ((k.hasSum.tendsto_sum_nat).const_add (F 0 z)).congr fun n => ?_
  unfold delta
  rw [Finset.sum_range_sub (fun i => F i z),add_sub_cancel]

theorem analytic (h : Family F G r d B C M) : DifferentiableOn ℂ (value F) (domain ι) := by
  intro z hz
  obtain ⟨D,u⟩ := neighborhood h hz
  obtain ⟨r,hr,w⟩ := Metric.eventually_nhds_iff_ball.mp u
  have b : ball z r ⊆ domain ι := fun x hx => (w x hx).1
  have m (n : ℕ) : DifferentiableOn ℂ (delta F n) (domain ι) := (h.analytic _).sub (h.analytic _)
  let d := r/2
  have e : 0 < d := half_pos hr
  have i : ball z d ⊆ ball z r := ball_subset_ball (half_le_self hr.le)
  have k : Summable fun n => delta F n z :=
    (series.mul_left D).of_norm_bounded fun n => u.self_of_nhds.2 n
  have g (n : ℕ) (x : ι → ℂ) (hx : x ∈ ball z d) :
      ‖fderiv ℂ (delta F n) x‖ ≤ (D*ratio^n + D*ratio^n)/d := by
    have y : ball x d ⊆ ball z r := ball_subset_ball'
      (le_trans (add_le_add le_rfl (le_of_lt (mem_ball.mp hx))) (add_halves r).le)
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball ((m n).mono (y.trans b)) _ e
    intro t ht
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add ((w t (y ht)).2 n) ((w x (i hx)).2 n))
  have f := hasFDerivAt_tsum_of_isPreconnected
    (((series.mul_left D).add (series.mul_left D)).div_const d) isOpen_ball
    (convex_ball z d).isPreconnected
    (fun n x hx => ((m n).differentiableAt (open_domain.mem_nhds (b (i hx)))).hasFDerivAt)
    g (mem_ball_self e) k (mem_ball_self e)
  exact (h.analytic 0 z hz).add f.differentiableAt.differentiableWithinAt

theorem tail (h : Family F G r d B C M) :
    0 ≤ total r d B C M ∧ ∀ n : ℕ, Bound (fun z => value F z - F n z) d (total r d B C M*ratio^n) := by
  obtain ⟨l,b⟩ := polynomial h
  let L := scale r d B C M * 4^d
  refine ⟨tsum_nonneg fun _ => by unfold ratio; positivity,
    fun n z y p q hz => ?_⟩
  have v := converges h (show z ∈ domain ι from fun i => neg_pos.mp (p.trans_le (hz i)))
  have t := ((v.comp (tendsto_add_atTop_nat n)).sub_const (F n z)).norm.mul_const (y^d)
  have u := ((series.mul_left L).hasSum.tendsto_sum_nat.mul_const (ratio^n)).mul_const
    ((1+‖z‖)^d)
  refine le_of_tendsto_of_tendsto t u (Eventually.of_forall fun m => ?_)
  change ‖F (m+n) z-F n z‖ * y^d ≤ (∑ j ∈ Finset.range m, L*ratio^j) * ratio^n * (1+‖z‖)^d
  have j : F (m+n) z - F n z = ∑ i ∈ Finset.range m, delta F (i+n) z := by
    symm
    simpa only [delta,add_right_comm _ 1 n,zero_add] using
      (Finset.sum_range_sub (fun i => F (i+n) z) m)
  rw [j]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_pos p _).le).trans
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc L,← pow_add]
  exact b _ z y p q hz

theorem growth (h : Family F G r d B C M) : 0 ≤ total r d B C M + B ∧ Bound (value F) d (total r d B C M + B) := by
  obtain ⟨l,b⟩ := tail h
  obtain ⟨p,w⟩ := h.bound
  refine ⟨by positivity,fun z y a c hz => ?_⟩
  have q := b 0 z y a c hz
  rw [pow_zero,mul_one] at q
  have k := w 0 z
  simp only [height,mul_zero,pow_zero,mul_one] at k
  refine (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add (value F z) (F 0 z))
    (pow_pos a d).le).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add q (mul_le_mul k (pow_le_pow_left₀ a.le
    (c.trans (le_add_of_nonneg_right (norm_nonneg _))) _) (by positivity) (by positivity))

end
end Theory.VectorTube
