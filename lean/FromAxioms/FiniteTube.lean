import FromAxioms.HeatWords
import FromAxioms.TubeGrowth

/-!
# Joint interpolation with any finite number of time gaps

Rotate all the gaps along one holomorphic curve. Each angle is
independent. The growth parameter r permits a product of r clipped
operators. The estimates depend on the minimum depth of the gaps.
-/
namespace FromAxioms.FiniteTube
open Complex Complex.HadamardThreeLines Filter Topology Metric
open HeatWords (domain)
open TwoTimeLimit (height height_pos height_ge ray sector reaches left_edge below)
open TubeGrowth (cost ratio series)
noncomputable section

variable {ι : Type} [Fintype ι]

def axis (s : ι → ℝ) := fun i => -(s i:ℂ)*I

def inside (a : ℝ) (z : ι → ℂ) : Prop := ∀ i, sector a (z i)

theorem interpolate {f : (ι → ℂ) → ℂ} {A B a : ℝ}
    (h : DifferentiableOn ℂ f (domain ι)) (c : Continuous f)
    (b : ∀ z, ‖f z‖ ≤ B) (l : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → ‖f (axis s)‖ ≤ A)
    (p : 0 < a) (q : a < 1) {z : ι → ℂ} (v : inside a z) :
    ‖f z‖ ≤ A ^ (1-a) * B ^ a := by
  let path := fun w : ℂ => fun i => ray a (z i) w
  let g := f ∘ path
  have d : Differentiable ℂ path := by
    apply differentiable_pi.mpr
    intro i
    change Differentiable ℂ (ray a (z i))
    unfold ray
    fun_prop
  have u : DifferentiableOn ℂ g (verticalStrip 0 1) :=
    h.comp d.differentiableOn (fun w hw i => below p (v i)
      (Set.Ioo_subset_Icc_self (show w.re ∈ Set.Ioo (0:ℝ) 1 from hw)))
  have j := norm_le_interp_of_mem_verticalClosedStrip₀₁' g (z := a)
    (show (a:ℂ).re ∈ Set.Icc (0:ℝ) 1 from ⟨p.le,q.le⟩)
    ⟨u,(c.comp d.continuous).continuousOn⟩
    (show BddAbove ((norm ∘ g) '' verticalClosedStrip 0 1) from
      ⟨B,by rintro _ ⟨w,_,rfl⟩; exact b _⟩)
    (a := A) (b := B) (by
      intro w hw
      choose s hs e using fun i => left_edge a (z i) (show w.re = 0 from hw)
      change ‖f (path w)‖ ≤ A
      rw [show path w = axis s from funext e]
      exact l s hs) (fun w _ => b _)
  have t : path (a:ℂ) = z := funext fun i => reaches p _
  simpa only [g,Function.comp_apply,t,ofReal_re] using j

structure Family (F : ℕ → (ι → ℂ) → ℂ) (G : (ι → ℝ) → ℂ) (r d : ℕ) : Prop where
  pos : 0 < r
  analytic : ∀ n, DifferentiableOn ℂ (F n) (domain ι)
  continuous : ∀ n, Continuous (F n)
  bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ n z, ‖F n z‖ ≤ B * height (r*n)
  rapid : ∃ C M : ℝ, 1 ≤ C ∧ 1 ≤ M ∧ ∀ (k n : ℕ) (s : ι → ℝ), (∀ i, 0 ≤ s i) →
    ‖F n (axis s) - G s‖ ≤ C*cost M d k / height (r*n)^k

variable {F : ℕ → (ι → ℂ) → ℂ} {G : (ι → ℝ) → ℂ} {r d : ℕ}

def delta (F : ℕ → (ι → ℂ) → ℂ) (n : ℕ) (z : ι → ℂ) := F (n+1) z - F n z

theorem monotone (r n : ℕ) : height (r*n) ≤ height (r*(n+1)) := by
  unfold height
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem increments (h : Family F G r d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : ℝ, 1/2 ≤ a → a < 1 → ∀ n z, inside a z →
      ‖delta F n z‖ * (1-a)^d ≤ D*ratio^n := by
  obtain ⟨C,M,c,m,v⟩ := h.rapid
  obtain ⟨B,b,w⟩ := h.bound
  let P := B*height r + B
  have o : 1 ≤ P := le_trans b (le_add_of_nonneg_left (mul_nonneg
    (zero_le_one.trans b) (height_pos r).le))
  let D := (C+C)*P*(2*M)^d
  have g : 0 ≤ D := by unfold D; positivity
  refine ⟨D,g,fun a p q n z hz => ?_⟩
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

def Bound (W : (ι → ℂ) → ℂ) (d : ℕ) (B : ℝ) : Prop :=
  ∀ (z : ι → ℂ) (y : ℝ), 0 < y → y ≤ 1 → (∀ i, y ≤ -(z i).im) →
    ‖W z‖ * y^d ≤ B * (1+‖z‖)^d

theorem polynomial (h : Family F G r d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, Bound (delta F n) d (D*ratio^n) := by
  obtain ⟨L,p,b⟩ := increments h
  refine ⟨L*4^d,by positivity,fun n z y hy uy s => ?_⟩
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

theorem depth {z : ι → ℂ} (p : z ∈ domain ι) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ ∀ i, y < -(z i).im := by
  have u : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ i, y < -(z i).im :=
    eventually_all.mpr fun i => (eventually_lt_nhds (neg_pos.mpr (p i))).filter_mono
      nhdsWithin_le_nhds
  exact ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Set.Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).and
    u).exists.imp fun _ h => ⟨h.1.1,h.1.2,h.2⟩

theorem open_domain : IsOpen (domain ι) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z h
  change ∀ᶠ w in 𝓝 z, ∀ i, (w i).im < 0
  exact eventually_all.mpr fun i => ((continuous_im.comp (continuous_apply i)).tendsto z
    ).eventually_lt_const (h i)

theorem neighborhood (h : Family F G r d) {z : ι → ℂ} (p : z ∈ domain ι) :
    ∃ D : ℝ, ∀ᶠ w in 𝓝 z, w ∈ domain ι ∧ ∀ n, ‖delta F n w‖ ≤ D*ratio^n := by
  obtain ⟨y,a,b,c⟩ := depth p
  obtain ⟨B,t,k⟩ := polynomial h
  have f : ∀ᶠ w in 𝓝 z, ∀ i, y < -(w i).im :=
    eventually_all.mpr fun i => ((continuous_im.comp (continuous_apply i)).neg.tendsto z
      ).eventually_const_lt (c i)
  refine ⟨B*(1+(‖z‖+1))^d / y^d,?_⟩
  filter_upwards [open_domain.mem_nhds p,f,(continuous_norm.tendsto z).eventually_lt_const
    (show ‖z‖ < ‖z‖+1 by linarith)] with w hw q j
  refine ⟨hw,fun n => ?_⟩
  rw [div_mul_eq_mul_div,mul_right_comm B]
  apply (le_div_iff₀ (by positivity)).mpr
  exact (k n w y a b (fun i => (q i).le)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) d) (by unfold ratio; positivity))

def value (F : ℕ → (ι → ℂ) → ℂ) (z : ι → ℂ) :=
  F 0 z + ∑' n, delta F n z

theorem converges (h : Family F G r d) {z : ι → ℂ} (hz : z ∈ domain ι) :
    Tendsto (fun n => F n z) atTop (𝓝 (value F z)) := by
  obtain ⟨D,u⟩ := neighborhood h hz
  have k : Summable fun n => delta F n z :=
    (series.mul_left D).of_norm_bounded fun n => u.self_of_nhds.2 n
  refine ((k.hasSum.tendsto_sum_nat).const_add (F 0 z)).congr fun n => ?_
  unfold delta
  rw [Finset.sum_range_sub (fun i => F i z),add_sub_cancel]

theorem analytic (h : Family F G r d) : DifferentiableOn ℂ (value F) (domain ι) := by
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

theorem tail (h : Family F G r d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Bound (fun z => value F z - F n z) d (K*ratio^n) := by
  obtain ⟨L,l,b⟩ := polynomial h
  refine ⟨∑' j : ℕ, L*ratio^j,tsum_nonneg fun _ => by unfold ratio; positivity,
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

theorem growth (h : Family F G r d) : ∃ K : ℝ, 0 ≤ K ∧ Bound (value F) d K := by
  obtain ⟨L,l,b⟩ := tail h
  obtain ⟨B,p,w⟩ := h.bound
  refine ⟨L+B,by positivity,fun z y a c hz => ?_⟩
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
end FromAxioms.FiniteTube
