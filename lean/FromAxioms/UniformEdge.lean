import FromAxioms.TubeEdge

/-!
# Cutoff error with a common polynomial weight

Summing the angular estimates starting at n bounds the whole remainder
by a geometric factor times the same weight for every n.
-/
namespace FromAxioms.TubeTail
open HeatInsertions TwoTimeLimit TubeGrowth Filter Topology
noncomputable section

def Bound (W : ℂ × ℂ → ℂ) (d : ℕ) (B : ℝ) : Prop :=
  ∀ (z : ℂ × ℂ) (y : ℝ), 0 < y → y ≤ 1 →
    y ≤ -z.1.im → y ≤ -z.2.im → ‖W z‖ * y^d ≤ B*(1+‖z‖)^d

variable {F : ℕ → ℂ × ℂ → ℂ} {G : ℝ → ℝ → ℂ} {d : ℕ}

theorem angular_tail (h : Approx F G) (e : Estimate F G d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ a : ℝ, 1/2 ≤ a → a < 1 → ∀ z, inside a z →
      ‖value F z - F n z‖ * (1-a)^d ≤ K*ratio^n := by
  obtain ⟨L,l,b⟩ := increments h e
  refine ⟨∑' j : ℕ, L*ratio^j,tsum_nonneg fun _ => by unfold ratio; positivity,
    fun n a p q z hz => ?_⟩
  have r := sub_pos.mpr q
  have v := converges h (show z ∈ tube from ⟨hz.1.1,hz.2.1⟩)
  have t := ((v.comp (tendsto_add_atTop_nat n)).sub_const (F n z)).norm.mul_const ((1-a)^d)
  have u := (series.mul_left L).hasSum.tendsto_sum_nat.mul_const (ratio^n)
  refine le_of_tendsto_of_tendsto t u (Eventually.of_forall fun m => ?_)
  change ‖F (m+n) z-F n z‖ * (1-a)^d ≤ (∑ j ∈ Finset.range m, L*ratio^j) * ratio^n
  have j : F (m+n) z - F n z = ∑ i ∈ Finset.range m, delta F (i+n) z := by
    symm
    simpa only [delta,add_right_comm _ 1 n,zero_add] using
      (Finset.sum_range_sub (fun i => F (i+n) z) m)
  rw [j]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_pos r _).le).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc,← pow_add]
  exact b a p q _ z hz

theorem tail (h : Approx F G) (e : Estimate F G d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Bound (fun z => value F z - F n z) d (K*ratio^n) := by
  obtain ⟨D,p,b⟩ := angular_tail h e
  refine ⟨D*4^d,by positivity,fun n z y hy uy s t => ?_⟩
  let R := 1+‖z‖
  have k : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let r := y/(4*R)
  have x : 0 < r := by unfold r; positivity
  have v : r*(4*R) = y := div_mul_cancel₀ _ (by positivity)
  have m : r ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 4*R)).mpr (by linarith)
  have f : ‖z‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have u := b n (1-r) (by linarith) (by linarith) z
    ⟨angle x ((norm_fst_le z).trans f) (by linarith) (v.le.trans s),
     angle x ((norm_snd_le z).trans f) (by linarith) (v.le.trans t)⟩
  rw [sub_sub_cancel] at u
  rw [← v,mul_pow,← mul_assoc,mul_right_comm D,mul_assoc (D*ratio^n),← mul_pow]
  exact mul_le_mul_of_nonneg_right u (by positivity)

end
end FromAxioms.TubeTail

/-!
# Uniformity in the growth constant

For a fixed joint Schwartz test the bound on the tested correlation
is linear in the growth constant and independent of the depth.
-/
namespace FromAxioms.UniformEdge
open TubeTail TubeEdge SchwartzEdge HeatInsertions Set Filter Topology MeasureTheory
noncomputable section

variable {W : Pair → ℂ} {d : ℕ} {B : ℝ}

def J (W : Pair → ℂ) (p : Test) (x : ℝ) := pairing (slice W) p (x^2)

def Estimate (d n : ℕ) : Prop :=
  ∀ p : Test, ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Pair → ℂ) (B : ℝ),
    DifferentiableOn ℂ W tube → 0 ≤ B → Bound W d B →
    ∀ x : ℝ, 0 < x → x ≤ 1 → ‖J W p x‖ * x^n ≤ C*B

theorem initial (d : ℕ) : Estimate d (2*d) := by
  intro p
  let A := ∫ x, ‖p x‖ * weight d x
  have a : 0 ≤ A := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (wp d x)
  refine ⟨A*5^d,by positivity,fun W B h b g t ht qt => ?_⟩
  have y : 0 < t^2 := pow_pos ht _
  have q := pow_le_one₀ ht.le qt (n := 2)
  have v := family h (d := d) ⟨B,b,g⟩
  have l := SchwartzEdge.integrable v p y q
  rw [J,pairing,pow_mul,mul_right_comm A,mul_assoc]
  apply (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_pos y d).le).trans
  unfold A
  rw [← integral_mul_const,← integral_mul_const]
  refine integral_mono (l.norm.mul_const _) ((dominated p d).mul_const _) (fun x => ?_)
  have f (r : ℝ) : r ≤ -(point r x).1.im ∧ r ≤ -(point r x).2.im := by simp [coords]
  have z := g (point (t^2) x) (t^2) y q (f _).1 (f _).2
  have u := weight_bound d x ((size y x).trans (by linarith))
  simp only [norm_mul,mul_assoc]
  rw [mul_comm (weight _ _) _,mul_assoc B]
  exact mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left u b)) (norm_nonneg _)

theorem equation (h : DifferentiableOn ℂ W tube) (b : 0 ≤ B) (g : Bound W d B) :
    WeakEdge.Equation (J W) (testDerivative dir) := by
  intro p x hx ex
  have u := (SchwartzEdge.derivative (family h (d := d) ⟨B,b,g⟩) p (x^2)
    (by positivity) (pow_le_one₀ hx.le ex)).scomp (h := fun y => y^2) x
      ((hasDerivAt_id' x).pow 2)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at u
  exact u

theorem reduce {m : ℕ} (a : Estimate d (m+2)) : Estimate d (m+1) := by
  intro p
  obtain ⟨C,c,u⟩ := a p
  obtain ⟨D,e,w⟩ := a (testDerivative dir p)
  refine ⟨C+2*D,by positivity,fun W B h b g t ht qt => ?_⟩
  have r := u W B h b g 1 zero_lt_one le_rfl
  rw [one_pow,mul_one] at r
  rw [add_mul,mul_assoc (2:ℝ)]
  refine le_trans (WeakEdge.improve ht qt (by positivity : 0 ≤ 2*(D*B))
    (fun x hx => equation h b g p x (ht.trans_le hx.1) hx.2) ?_) (add_le_add r le_rfl)
  intro x hx
  have l := ht.trans_le hx.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_mul,Complex.norm_I,one_mul]
  have j := mul_le_of_le_one_right (norm_nonneg (J W (testDerivative dir p) x)) hx.2
  linarith only [w W B h b g x l hx.2,mul_le_mul_of_nonneg_right j (pow_pos l (m+2)).le]

theorem first {m : ℕ} (a : Estimate d m) : Estimate d 1 := by
  induction m with
  | zero =>
    intro p
    obtain ⟨C,c,u⟩ := a p
    refine ⟨C,c,fun W B h b g x hx q => ?_⟩
    have j := u W B h b g x hx q
    rw [pow_zero,mul_one] at j
    rw [pow_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) q).trans j
  | succ m ih =>
    cases m with
    | zero => exact a
    | succ n => exact ih (reduce a)

theorem uniform (d : ℕ) (p : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Pair → ℂ) (B : ℝ),
      DifferentiableOn ℂ W tube → 0 ≤ B → Bound W d B →
      ∀ y : ℝ, 0 < y → y ≤ 1 → ‖pairing (slice W) p y‖ ≤ C*B := by
  have a := first (initial d)
  obtain ⟨C,c,u⟩ := a p
  obtain ⟨D,e,w⟩ := a (testDerivative dir p)
  refine ⟨C+2*D,by positivity,fun W B h b g y hy q => ?_⟩
  let K : NNReal := ⟨2*(D*B),by positivity⟩
  have i : LipschitzOnWith K (J W p) (Ioc 0 1) := by
    apply (convex_Ioc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => (equation h b g p x hx.1 hx.2).hasDerivWithinAt)
    intro x hx
    change ‖(2*x:ℝ) • (Complex.I * J W (testDerivative dir p) x)‖ ≤ 2*(D*B)
    have j := w W B h b g x hx.1 hx.2
    rw [pow_one] at j
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos zero_lt_two hx.1),norm_mul,
      Complex.norm_I,one_mul]
    linarith only [j]
  have s := u W B h b g 1 zero_lt_one le_rfl
  rw [one_pow,mul_one] at s
  have hx : Real.sqrt y ∈ Ioc (0:ℝ) 1 := ⟨Real.sqrt_pos.mpr hy,by
    simpa using Real.sqrt_le_sqrt q⟩
  have k := i.dist_le_mul 1 ⟨zero_lt_one,le_rfl⟩ _ hx
  rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2)] at k
  have z := (norm_le_norm_add_norm_sub _ _).trans (add_le_add s
    (k.trans (mul_le_of_le_one_right K.coe_nonneg (sub_le_self _ hx.1.le))))
  rw [add_mul,mul_assoc (2:ℝ)]
  rw [J,Real.sq_sqrt hy.le] at z
  exact z

end
end FromAxioms.UniformEdge
