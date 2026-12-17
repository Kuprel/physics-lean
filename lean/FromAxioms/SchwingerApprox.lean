import FromAxioms.SchwingerGrowth

/-!
# Approximation in a weighted uniform norm

On a large product of balls use Stone–Weierstrass, then multiply by a
smooth product cutoff. The error is small even after multiplying by a
prescribed power of the joint norm. The compact tensor factors can be
put into a common time slab.
-/
namespace FromAxioms.SchwingerApprox
open Finset
open BulkDistribution (Plane Test)
open SchwingerGrowth (Points Joint tensor)
open scoped ContDiff
noncomputable section
variable {k : ℕ}

/-- Finite real linear combinations of products of smooth functions. -/
inductive Sums (P : (Plane → ℝ) → Prop) : (Points k → ℝ) → Prop
  | pure (f : Fin k → Plane → ℝ) (h : ∀ i, P (f i)) : Sums P (tensor f)
  | add {F G} : Sums P F → Sums P G → Sums P (fun x => F x + G x)
  | scale (a : ℝ) {F} : Sums P F → Sums P (fun x => a * F x)

def Smooth (f : Plane → ℝ) := ContDiff ℝ ∞ f
def Local (f : Plane → ℝ) := Smooth f ∧ HasCompactSupport f

theorem const (r : ℝ) : Sums (k := k) Smooth (fun _ => r) := by
  simpa [tensor] using (Sums.pure (k := k) (P := Smooth) (fun _ _ => 1)
    (fun _ => contDiff_const)).scale r

theorem times {F G : Points k → ℝ} (p : Sums Smooth F) (q : Sums Smooth G) :
    Sums Smooth (fun x => F x * G x) := by
  induction p with
  | add _ _ a b => simp_rw [add_mul]; exact a.add b
  | scale r _ a => simp_rw [mul_assoc]; exact a.scale r
  | pure f h =>
    induction q with
    | add _ _ a b => simp_rw [mul_add]; exact a.add b
    | scale r _ a => simp_rw [mul_left_comm _ r]; exact a.scale r
    | pure g u =>
      rw [show (fun x => tensor f x * tensor g x) =
        tensor (fun i x => f i x * g i x) by funext x; simp [tensor,prod_mul_distrib]]
      exact Sums.pure _ (fun i => ContDiff.mul (h i) (u i))

def algebra (k : ℕ) : Subalgebra ℝ C(Points k,ℝ) where
  carrier := {F | Sums Smooth (fun x => F x)}
  algebraMap_mem' := const
  mul_mem' := times
  add_mem' := Sums.add
  zero_mem' := const 0
  one_mem' := const 1

theorem separates (k : ℕ) : (algebra k).SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨p,a,u⟩ : ∃ p : Plane → ℝ, Smooth p ∧ p (x i) ≠ p (y i) := by
    by_cases b : (x i).1 = (y i).1
    · exact ⟨Prod.snd,contDiff_snd,fun e => hi (Prod.ext b e)⟩
    exact ⟨Prod.fst,contDiff_fst,b⟩
  let g : C(Points k,ℝ) := ⟨fun z => p (z i), a.continuous.comp (continuous_apply i)⟩
  refine ⟨_,⟨g,?_,rfl⟩,u⟩
  let f (j : Fin k) := if j = i then p else fun _ => (1:ℝ)
  have v (j) : Smooth (f j) := by unfold f; split; exact a; exact contDiff_const
  have e : (fun z => g z) = tensor f := by
    funext z
    simp [g,tensor,f,ite_apply]
  change Sums Smooth (fun z => g z)
  rw [e]
  exact Sums.pure f v

theorem localize {F : Points k → ℝ} (h : Sums Smooth F) {b : Plane → ℝ} (p : Local b) :
    Sums Local (fun x => F x * tensor (fun _ => b) x) := by
  induction h with
  | add _ _ a c => simp_rw [add_mul]; exact a.add c
  | scale r _ a => simp_rw [mul_assoc]; exact a.scale r
  | pure f u =>
    rw [show (fun x => tensor f x * tensor (fun _ => b) x) =
      tensor (fun i x => f i x * b x) by funext x; simp only [tensor,prod_mul_distrib]]
    exact Sums.pure _ (fun i => ⟨ContDiff.mul (u i) p.1,p.2.mul_left⟩)

theorem window {r : ℝ} (p : 0 < r) :
    ∃ b : Plane → ℝ, Local b ∧ (∀ z, b z ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ z, ‖z‖ ≤ r → b z = 1) ∧ ∀ z, r+1 < ‖z‖ → b z = 0 := by
  let u : ContDiffBump (0:ℝ) := ⟨r,r+1,p,lt_add_one _⟩
  let b (z : Plane) := u z.1 * u z.2
  have outside (z : Plane) (h : r+1 < ‖z‖) : b z = 0 := by
    rw [Prod.norm_def,lt_max_iff] at h
    rcases h with a|a
    · exact mul_eq_zero_of_left (u.zero_of_le_dist (by rw [dist_zero_right]; exact a.le)) _
    exact mul_eq_zero_of_right _ (u.zero_of_le_dist (by rw [dist_zero_right]; exact a.le))
  have c : HasCompactSupport b := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (r+1))
    intro z h
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at h
    exact outside z h
  refine ⟨b,⟨(u.contDiff.comp contDiff_fst).mul (u.contDiff.comp contDiff_snd),c⟩,
    fun z => ⟨mul_nonneg u.nonneg u.nonneg,mul_le_one₀ u.le_one u.nonneg u.le_one⟩,
    fun z h => ?_,outside⟩
  rw [Prod.norm_def,max_le_iff] at h
  have e (x : ℝ) (a : ‖x‖ ≤ r) : u x = 1 :=
    u.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact a)
  simp only [b,e _ h.1,e _ h.2,one_mul]

theorem tail (F : Joint k) (d : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, r < ‖x‖ → (1+‖x‖)^d * |F x| ≤ δ := by
  let C := 2^(d+1) * (Finset.Iic (d+1,0)).sup (schwartzSeminormFamily ℝ (Points k) ℝ) F
  refine ⟨|C|/δ+1,by positivity,fun x hx => ?_⟩
  have a := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (d+1,0)) (k := d+1) (n := 0) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_succ',mul_assoc] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+‖x‖)
  have u : |C|/δ ≤ 1 + ‖x‖ := by linarith
  exact a.trans ((le_abs_self C).trans ((div_le_iff₀ p).mp u))

theorem approximate (F : Joint k) (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ G : Points k → ℝ, Sums Local G ∧ ∀ x, (1+‖x‖)^d * |F x - G x| ≤ ε := by
  obtain ⟨r,a,h⟩ := tail F d (half_pos p)
  obtain ⟨b,c,q,u,v⟩ := window a
  let B : Points k → ℝ := tensor (fun _ => b)
  have pos (x) : 0 ≤ B x := prod_nonneg fun _ _ => (q _).1
  have le (x) : B x ≤ 1 := prod_le_one (fun _ _ => (q _).1) (fun _ _ => (q _).2)
  have inside (x : Points k) (hx : ‖x‖ ≤ r) : B x = 1 :=
    prod_eq_one fun i _ => u _ ((norm_le_pi_norm x i).trans hx)
  have outside (x : Points k) (hx : r+1 < ‖x‖) : B x = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, r+1 < ‖x i‖ := by
      by_contra! e
      exact hx.not_ge ((pi_norm_le_iff_of_nonneg (by positivity)).mpr e)
    exact prod_eq_zero (mem_univ i) (v _ hi)
  let C := (1+(r+1))^d
  have z : 0 < C := by unfold C; positivity
  obtain ⟨g,m,w⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (separates k) ⟨F,F.continuous⟩ (isCompact_closedBall 0 (r+1)) (div_pos (half_pos p) z)
  refine ⟨fun x => g x * B x,localize (F := fun x => g x) m c,fun x => ?_⟩
  have e : (1+‖x‖)^d * |F x * (1-B x)| ≤ ε/2 := by
    rcases le_or_gt ‖x‖ r with hx|hx
    · simpa [inside x hx] using (half_pos p).le
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (le x))]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (sub_le_self _ (pos x))) (by positivity)).trans (h _ hx)
  have l : (1+‖x‖)^d * |(g x - F x)*B x| ≤ ε/2 := by
    rcases le_or_gt ‖x‖ (r+1) with hx|hx
    · have z' : |g x - F x| < ε/2 / C := by
        rw [← Real.norm_eq_abs]
        exact w x (by rwa [Metric.mem_closedBall,dist_zero_right])
      rw [abs_mul,abs_of_nonneg (pos _)]
      refine le_trans ?_ ((lt_div_iff₀' z).mp z').le
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) d)
        (mul_le_of_le_one_right (abs_nonneg _) (le _)) (mul_nonneg (abs_nonneg _) (pos x)) z.le
    simpa [outside x hx] using (half_pos p).le
  rw [show F x - g x * B x = F x * (1-B x) - (g x - F x)*B x by ring]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans
    (by rw [mul_add]; exact (add_le_add e l).trans_eq (add_halves ε))

end
end FromAxioms.SchwingerApprox
