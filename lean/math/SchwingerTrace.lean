import math.FiniteIdentity

/-!
# Vanishing of a tested analytic function at a real edge

The transport equation trades differentiation in depth for differentiation
of the test. A uniform bound down to depth zero follows by reparametrizing
depth as a square. If the boundary functional kills a test and its first
derivative, the tested function vanishes at least quadratically. The
constant varies continuously with the test.
-/
namespace Theory.SchwingerTrace
open Filter Topology Set
open WeakEdge (Control)
noncomputable section

theorem from_zero {f g : ℝ → ℂ} {B y : ℝ} (b : 0 ≤ B) (p : 0 < y)
    (d : ∀ x ∈ Ioc 0 y, HasDerivAt f (g x) x)
    (h : ∀ x ∈ Ioc 0 y, ‖g x‖ ≤ B) (l : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ‖f y‖ ≤ B * y := by
  let K : NNReal := ⟨B,b⟩
  have e : LipschitzOnWith K f (Ioc 0 y) := by
    exact (convex_Ioc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x u => (d x u).hasDerivWithinAt) (fun x u => h x u)
  have u : Tendsto (fun x => dist (f y) (f x)) (𝓝[>] 0) (𝓝 ‖f y‖) := by
    simpa using (tendsto_const_nhds (x := f y)).dist l
  apply le_of_tendsto u
  filter_upwards [Ioc_mem_nhdsGT p] with x hx
  refine (e.dist_le_mul y ⟨p,le_rfl⟩ x hx).trans ?_
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hx.1.le) b

variable {X : Type} [TopologicalSpace X] [Zero X] {F : X → ℝ → ℂ} {D : X → X}

/-- A continuous envelope for all depths in (0,1]. -/
theorem uniform (c : Continuous D) (z : D 0 = 0)
    (h : ∀ p y, 0 < y → y ≤ 1 → HasDerivAt (F p) (Complex.I * F (D p) y) y)
    {m : ℕ} (b : Control F m) :
    ∃ A : X → ℝ, Continuous A ∧ A 0 = 0 ∧ ∀ p, 0 ≤ A p ∧ ∀ y, 0 < y → y ≤ 1 → ‖F p y‖ ≤ A p := by
  let J (p : X) (x : ℝ) := F p (x^2)
  have k : WeakEdge.Equation J D := by
    intro p x hx ex
    have u := (h p (x^2) (by positivity) (pow_le_one₀ hx.le ex)).scomp (h := fun y => y^2) x
      ((hasDerivAt_id' x).pow 2)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at u
    exact u
  have j : Control J (2*m) := by
    obtain ⟨A,e,r,u⟩ := b
    refine ⟨A,e,r,fun p => ⟨(u p).1,fun x hx q => ?_⟩⟩
    rw [pow_mul]
    exact (u p).2 _ (by positivity) (pow_le_one₀ hx.le q)
  obtain ⟨A,a,r,u⟩ := WeakEdge.first c z k j
  refine ⟨fun p => A p + 2*A (D p),a.add (continuous_const.mul (a.comp c)),by simp [z,r],fun p =>
    ⟨add_nonneg (u p).1 (mul_nonneg zero_le_two (u _).1),fun y q r => ?_⟩⟩
  let K : NNReal := ⟨2*A (D p),mul_nonneg zero_le_two (u _).1⟩
  have i : LipschitzOnWith K (J p) (Ioc 0 1) := by
    apply (convex_Ioc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x (hx : x ∈ Ioc (0:ℝ) 1) => (k p x hx.1 hx.2).hasDerivWithinAt)
    intro x hx
    change ‖(2*x:ℝ) • (Complex.I * J (D p) x)‖ ≤ 2*A (D p)
    have e := (u (D p)).2 x hx.1 hx.2
    rw [pow_one] at e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos zero_lt_two hx.1),norm_mul,
      Complex.norm_I,one_mul]
    linarith only [e]
  have v := (u p).2 1 zero_lt_one le_rfl
  rw [one_pow,mul_one] at v
  have t : √y ∈ Ioc (0:ℝ) 1 := ⟨Real.sqrt_pos.mpr q,Real.sqrt_le_one.mpr r⟩
  have l := i.dist_le_mul 1 ⟨zero_lt_one,le_rfl⟩ _ t
  rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr t.2)] at l
  have e : J p (√y) = F p y := congrArg (F p) (Real.sq_sqrt q.le)
  rw [← e]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add v
    (l.trans (mul_le_of_le_one_right K.coe_nonneg (sub_le_self _ t.1.le))))

theorem quadratic (c : Continuous D) (z : D 0 = 0)
    (h : ∀ p y, 0 < y → y ≤ 1 → HasDerivAt (F p) (Complex.I * F (D p) y) y)
    {m : ℕ} (b : Control F m) :
    ∃ C : X → ℝ, Continuous C ∧ ∀ p, Tendsto (F p) (𝓝[>] 0) (𝓝 0) →
      Tendsto (F (D p)) (𝓝[>] 0) (𝓝 0) → ∀ y, 0 < y → y ≤ 1 → ‖F p y‖ ≤ C p * y^2 := by
  obtain ⟨A,a,_,u⟩ := uniform c z h b
  refine ⟨fun p => A (D (D p)),(a.comp c).comp c,fun p l g y q r => ?_⟩
  have k := (u (D (D p))).1
  rw [sq,← mul_assoc]
  refine from_zero (mul_nonneg k q.le) q (fun x hx => h p x hx.1 (hx.2.trans r)) ?_ l
  intro x hx
  rw [norm_mul,Complex.norm_I,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.2 k)
  refine from_zero k hx.1 (fun s hs => h (D p) s hs.1 (hs.2.trans (hx.2.trans r))) ?_ g
  intro s hs
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (u _).2 s hs.1 (hs.2.trans (hx.2.trans r))

end
end Theory.SchwingerTrace
