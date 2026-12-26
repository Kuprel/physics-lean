import Mathlib
import math.Irreducible

/-!
# Weak limits from polynomial bounds and a transport equation

After writing depth as x² the derivative of a tested correlation has
a factor 2x. Moving differentiation to the test thus improves a power
bound all the way to a Lipschitz estimate at the boundary. All bounds
stay continuous in the test, so the limit defines a distribution.
-/
namespace Theory.WeakEdge
open Set Filter Topology
noncomputable section

private theorem barrier {m : ℕ} {x : ℝ} (hx : 0 < x) (C K : ℝ) :
    HasDerivAt (fun y : ℝ => K-C/y^(m+1)) (C*(m+1:ℝ)/x^(m+2)) x := by
  have h := ((hasDerivAt_const x C).div ((hasDerivAt_id' x).pow (m+1))
    (show x^(m+1) ≠ 0 by positivity)).const_sub K
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,zero_mul,zero_sub,neg_div,neg_neg]
  rw [pow_succ x (m+1),pow_succ x m]
  field_simp

theorem improve {f g : ℝ → ℂ} {t C : ℝ} {m : ℕ} (p : 0 < t) (q : t ≤ 1) (c : 0 ≤ C)
    (h : ∀ x ∈ Icc t 1, HasDerivAt f (g x) x)
    (u : ∀ x ∈ Icc t 1, ‖g x‖ * x^(m+2) ≤ C) :
    ‖f t‖*t^(m+1) ≤ ‖f 1‖ + C := by
  let K := C/t^(m+1)
  have x (y : ℝ) (hy : y ∈ Icc t 1) := barrier (m := m) (p.trans_le hy.1) C K
  have w := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun y => f y - f t) (a := t) (b := 1)
    (fun y hy => ((h y hy).sub_const _).continuousAt.continuousWithinAt)
    (fun y hy => ((h y (Ico_subset_Icc_self hy)).sub_const _).hasDerivWithinAt)
    (B := fun y => K-C/y^(m+1)) (by simp [K])
    (fun y hy => (x y hy).continuousAt.continuousWithinAt)
    (fun y hy => (x y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (fun y hy => by
      have r := p.trans_le hy.1
      exact (le_div_iff₀ (by positivity)).mpr ((u y (Ico_subset_Icc_self hy)).trans
        (by nlinarith only [mul_nonneg c (Nat.cast_nonneg (α := ℝ) m)])))
    (right_mem_Icc.mpr q)
  have j : ‖f t‖ ≤ ‖f 1‖+K := (norm_le_norm_add_norm_sub _ _).trans
    (add_le_add le_rfl (w.trans (sub_le_self _ (by positivity))))
  apply (mul_le_mul_of_nonneg_right j (pow_pos p _).le).trans
  rw [add_mul,show K*t^(m+1) = C from div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ p.le q)) le_rfl

variable {X : Type*} [TopologicalSpace X] [Zero X] {J : X → ℝ → ℂ} {D : X → X}

def Control (J : X → ℝ → ℂ) (n : ℕ) : Prop :=
  ∃ A : X → ℝ, Continuous A ∧ A 0 = 0 ∧ ∀ p, 0 ≤ A p ∧
    ∀ x : ℝ, 0 < x → x ≤ 1 → ‖J p x‖*x^n ≤ A p

def Equation (J : X → ℝ → ℂ) (D : X → X) : Prop :=
  ∀ p x, 0 < x → x ≤ 1 → HasDerivAt (J p) ((2*x:ℝ) • (Complex.I * J (D p) x)) x

theorem reduce (c : Continuous D) (z : D 0 = 0) (h : Equation J D) (m : ℕ)
    (b : Control J (m+2)) : Control J (m+1) := by
  obtain ⟨A,e,r,u⟩ := b
  refine ⟨fun p => A p + 2*A (D p),e.add (continuous_const.mul (e.comp c)),
    by simp [z,r],fun p => ⟨add_nonneg (u p).1 (mul_nonneg zero_le_two (u _).1),
      fun t ht qt => ?_⟩⟩
  have w := (u p).2 1 zero_lt_one le_rfl
  rw [one_pow,mul_one] at w
  refine le_trans (improve ht qt (mul_nonneg zero_le_two (u (D p)).1)
    (fun x hx => h p x (ht.trans_le hx.1) hx.2) ?_) (add_le_add w le_rfl)
  intro x hx
  have a := ht.trans_le hx.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_mul,Complex.norm_I,one_mul]
  have j := mul_le_of_le_one_right (norm_nonneg (J (D p) x)) hx.2
  linarith only [(u (D p)).2 x a hx.2,mul_le_mul_of_nonneg_right j (pow_pos a (m+2)).le]

theorem first (c : Continuous D) (z : D 0 = 0) (h : Equation J D) {m : ℕ}
    (b : Control J m) : Control J 1 := by
  induction m with
  | zero =>
    obtain ⟨A,e,r,u⟩ := b
    refine ⟨A,e,r,fun p => ⟨(u p).1,fun t ht qt => ?_⟩⟩
    simpa only [pow_one,pow_zero,mul_one] using
      (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_pos ht 0).le) qt).trans
        ((u p).2 t ht qt)
  | succ m ih =>
    cases m with
    | zero => exact b
    | succ n => exact ih (reduce c z h n b)

theorem boundedLimit (c : Continuous D) (z : D 0 = 0) (h : Equation J D) {m : ℕ}
    (b : Control J m) :
    ∃ A : X → ℝ, Continuous A ∧ A 0 = 0 ∧ ∀ p, ∃ w, Tendsto (J p) (𝓝[>] 0) (𝓝 w) ∧
      ‖w‖ ≤ A p := by
  obtain ⟨A,e,r,u⟩ := first c z h b
  refine ⟨fun p => A p + 2*A (D p),e.add (continuous_const.mul (e.comp c)),
    by simp [z,r],fun p => ?_⟩
  let K : NNReal := ⟨2*A (D p),mul_nonneg zero_le_two (u (D p)).1⟩
  have i : LipschitzOnWith K (J p) (Ioc 0 1) := by
    apply (convex_Ioc (0:ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx => (h p x hx.1 hx.2).hasDerivWithinAt)
    intro x hx
    change ‖(2*x:ℝ) • (Complex.I * J (D p) x)‖ ≤ 2*A (D p)
    have j := (u (D p)).2 x hx.1 hx.2
    rw [pow_one] at j
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos zero_lt_two hx.1),norm_mul,
      Complex.norm_I,one_mul]
    linarith only [j]
  have v : Cauchy (𝓝[>] (0:ℝ)) := cauchy_nhds.mono nhdsWithin_le_nhds
  have a := Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨w,l⟩ := cauchy_map_iff_exists_tendsto.mp
    (v.map_of_le i.uniformContinuousOn (le_principal_iff.mpr a))
  refine ⟨w,l,le_of_tendsto l.norm ?_⟩
  filter_upwards [a] with x hx
  have s := (u p).2 1 zero_lt_one le_rfl
  rw [one_pow,mul_one] at s
  have k := i.dist_le_mul 1 ⟨zero_lt_one,le_rfl⟩ x hx
  rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2)] at k
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add s
    (k.trans (mul_le_of_le_one_right K.coe_nonneg (sub_le_self _ hx.1.le))))

theorem limit {F : X → ℝ → ℂ} (c : Continuous D) (z : D 0 = 0)
    (h : ∀ p y, 0 < y → y ≤ 1 → HasDerivAt (F p) (Complex.I * F (D p) y) y)
    {m : ℕ} (b : Control F m) :
    ∃ A : X → ℝ, Continuous A ∧ A 0 = 0 ∧ ∀ p, ∃ w, Tendsto (F p) (𝓝[>] 0) (𝓝 w) ∧
      ‖w‖ ≤ A p := by
  let J (p : X) (x : ℝ) := F p (x^2)
  have k : Equation J D := by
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
  obtain ⟨A,e,r,u⟩ := boundedLimit c z k j
  refine ⟨A,e,r,fun p => ?_⟩
  obtain ⟨w,l,o⟩ := u p
  have t : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with y hy using Real.sqrt_pos.mpr hy
  refine ⟨w,(l.comp t).congr' ?_,o⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply,J,Real.sq_sqrt (le_of_lt (show 0 < y from hy))]

/-- Linearity for each positive depth passes to continuity and linearity on the edge. -/
theorem distribution {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {F : E → ℝ → ℂ} {T : E → E}
    (c : Continuous T) (z : T 0 = 0)
    (h : ∀ p y, 0 < y → y ≤ 1 → HasDerivAt (F p) (Complex.I * F (T p) y) y)
    {m : ℕ} (b : Control F m)
    (add : ∀ p q y, 0 < y → y ≤ 1 → F (p+q) y = F p y + F q y)
    (scale : ∀ (a : ℂ) p y, 0 < y → y ≤ 1 → F (a • p) y = a • F p y) :
    ∃ L : E →L[ℂ] ℂ, ∀ p, Tendsto (F p) (𝓝[>] 0) (𝓝 (L p)) := by
  obtain ⟨A,e,r,u⟩ := limit c z h b
  choose W l o using u
  have i := Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)
  let L : E →ₗ[ℂ] ℂ := {
    toFun := W
    map_add' := fun p q => tendsto_nhds_unique (l (p+q)) (((l p).add (l q)).congr'
      (by filter_upwards [i] with y hy using (add p q y hy.1 hy.2).symm))
    map_smul' := fun a p => tendsto_nhds_unique (l (a • p)) (((l p).const_smul a).congr'
      (by filter_upwards [i] with y hy using (scale a p y hy.1 hy.2).symm)) }
  have j : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    change Tendsto L (𝓝 0) (𝓝 (L 0))
    rw [map_zero]
    exact squeeze_zero_norm' (Eventually.of_forall o) (r ▸ e.tendsto 0)
  exact ⟨⟨L,j⟩,l⟩

end
end Theory.WeakEdge
