import FromAxioms.SpinElementary
import FromAxioms.CentralPhases

/-!
# Phase choices on the two spinor shear groups

Conjugation by a diagonal matrix dilates each shear group. This forces
the commutators of lifts inside either shear group to be trivial.
The half turn reverses both shears, so a commutator with that turn gives
a canonical additive lift. Everything is continuous in the quotient
topology and equivariant under the normalizer of the diagonal.
-/
namespace FromAxioms.SpinRootLift

open SpinFrame SpinElementary CentralPhases
open scoped commutatorElement
noncomputable section

variable {U Q : Type*} [Group U] [Group Q] [TopologicalSpace U] [TopologicalSpace Q]
  (D : Extension U Q) (ρ : Spinor →* Q)

def turn : Spinor := H Complex.I

theorem W_turn {t : ℂ} (ht : t ≠ 0) : W t * turn * (W t)⁻¹ = -turn := by
  rw [mul_inv_eq_iff_eq_mul]
  apply mat_injective
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, mat_mul, mat_neg, W_mat ht, H_mat Complex.I_ne_zero, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.inv_I, mul_comm]

theorem H_turn {t : ℂ} (ht : t ≠ 0) : H t * turn * (H t)⁻¹ = turn := by
  rw [mul_inv_eq_iff_eq_mul]
  unfold turn
  rw [← H_mul ht Complex.I_ne_zero, ← H_mul Complex.I_ne_zero ht, mul_comm]

def root (f : ℂ → Spinor) (z : ℂ) : U :=
  D.comm (ρ turn) (ρ (f (-z/2)))

theorem root_projects (f : ℂ → Spinor) (add : ∀ a b, f (a+b) = f a * f b)
    (rev : ∀ z, turn * f z * turn⁻¹ = f (-z)) (z : ℂ) :
    D.π (root D ρ f z) = ρ (f z) := by
  rw [root, D.project_comm, commutatorElement_def, ← map_inv, ← map_inv, ← map_mul,
    ← map_mul, ← map_mul, rev]
  congr 1
  rw [mul_inv_eq_iff_eq_mul, ← add]
  congr 1
  ring

theorem dilation (f : ℂ → Spinor) (add : ∀ a b, f (a+b) = f a * f b)
    (dil : ∀ (n : ℕ), n ≠ 0 → ∃ h : Spinor, ∀ z, h * f z * h⁻¹ = f (n*z))
    (x y : ℂ) : D.comm (ρ (f x)) (ρ (f y)) = 1 := by
  have cp (a b : ℂ) : Commute (ρ (f a)) (ρ (f b)) := by
    show ρ _ * ρ _ = ρ _ * ρ _
    rw [← map_mul, ← map_mul, ← add, ← add, add_comm]
  have pow (n : ℕ) (a : ℂ) : ρ (f (n*a)) = ρ (f a) ^ n := by
    induction n with
    | zero =>
      have h : f 0 = 1 := by
        apply mul_right_cancel (b := f 0)
        rw [← add, zero_add, one_mul]
      simp [h]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, add, map_mul, ih, pow_succ]
  let b := D.comm (ρ (f x)) (ρ (f y))
  have key (n : ℕ) (hn : n ≠ 0) : (b ^ n)^n = b := by
    obtain ⟨h,hh⟩ := dil n hn
    have he := D.invariant (cp x y) (ρ h)
    simp only [← map_inv, ← map_mul, hh, pow] at he
    rw [D.power_right ((cp x y).pow_left n), ← D.flip (ρ (f y)),
      D.power_right (cp x y).symm, ← inv_pow, D.flip] at he
    exact he
  have h3 : b^3 = 1 := by
    apply mul_right_cancel (b := b)
    rw [one_mul, ← pow_succ, show 3+1 = 2*2 from rfl, pow_mul, key 2 (by decide)]
  have h := key 3 (by decide)
  rw [h3, one_pow] at h
  exact h.symm

theorem root_add (f : ℂ → Spinor) (add : ∀ a b, f (a+b) = f a * f b)
    (rev : ∀ z, turn * f z * turn⁻¹ = f (-z))
    (dil : ∀ (n : ℕ), n ≠ 0 → ∃ h : Spinor, ∀ z, h * f z * h⁻¹ = f (n*z))
    (x y : ℂ) : root D ρ f (x+y) = root D ρ f x * root D ρ f y := by
  have hx := D.project (ρ (f (-x/2)))
  have hy := D.project (ρ (f (-y/2)))
  have he : D.comm (ρ (f (-x/2))) (ρ (f y)) = 1 := dilation D ρ f add dil _ _
  rw [D.comm_eq hx (root_projects D ρ f add rev y), commutatorElement_eq_one_iff_mul_comm] at he
  have hxy : D.π (D.rep (ρ (f (-x/2))) * D.rep (ρ (f (-y/2)))) = ρ (f (-(x+y)/2)) := by
    rw [map_mul, hx, hy, ← map_mul, ← add, neg_add, add_div, add_comm]
  rw [root, D.comm_eq (D.project _) hxy, commutatorElement_mul_right_eq_mul_conj]
  change root D ρ f x * D.rep (ρ (f (-x/2))) * root D ρ f y *
    (D.rep (ρ (f (-x/2))))⁻¹ = _
  rw [mul_assoc (root D ρ f x) _ (root D ρ f y), he]
  group

def upper := root D ρ X
def lower := root D ρ Y

theorem rev_X (z : ℂ) : turn * X z * turn⁻¹ = X (-z) := by
  rw [turn, H_X Complex.I_ne_zero, Complex.I_sq, neg_one_mul]

theorem rev_Y (z : ℂ) : turn * Y z * turn⁻¹ = Y (-z) := by
  rw [turn, H_Y Complex.I_ne_zero, inv_pow, Complex.I_sq, inv_neg, inv_one, neg_one_mul]

theorem dil_X (n : ℕ) (hn : n ≠ 0) :
    ∃ h : Spinor, ∀ z, h * X z * h⁻¹ = X (n*z) := by
  have ht : (↑(Real.sqrt n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
  exact ⟨H (Real.sqrt n), fun z => by
    rw [H_X ht, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]⟩

theorem dil_Y (n : ℕ) (hn : n ≠ 0) :
    ∃ h : Spinor, ∀ z, h * Y z * h⁻¹ = Y (n*z) := by
  have ht : (↑(Real.sqrt n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
  exact ⟨H (↑(Real.sqrt n) : ℂ)⁻¹, fun z => by
    rw [H_Y (inv_ne_zero ht), inv_inv, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]⟩

theorem upper_add (x y : ℂ) : upper D ρ (x+y) = upper D ρ x * upper D ρ y :=
  root_add D ρ X X_add rev_X dil_X x y

theorem lower_add (x y : ℂ) : lower D ρ (x+y) = lower D ρ x * lower D ρ y :=
  root_add D ρ Y Y_add rev_Y dil_Y x y

@[simp] theorem upper_proj (x : ℂ) : D.π (upper D ρ x) = ρ (X x) :=
  root_projects D ρ X X_add rev_X x

@[simp] theorem lower_proj (x : ℂ) : D.π (lower D ρ x) = ρ (Y x) :=
  root_projects D ρ Y Y_add rev_Y x

theorem continuous_root [IsTopologicalGroup U] (c : Continuous ρ)
    (f : ℂ → Spinor) (hf : Continuous f) : Continuous (root D ρ f) :=
  D.continuous_comm.comp (continuous_const.prodMk (c.comp (hf.comp (by fun_prop))))

def weyl (t : ℂ) := upper D ρ t * lower D ρ (-t⁻¹) * upper D ρ t
def diag (t : ℂ) := weyl D ρ t * weyl D ρ (-1)

@[simp] theorem weyl_proj (t : ℂ) : D.π (weyl D ρ t) = ρ (W t) := by
  simp only [weyl, W, map_mul, upper_proj, lower_proj]

@[simp] theorem diag_proj (t : ℂ) : D.π (diag D ρ t) = ρ (H t) := by
  simp only [diag, H, map_mul, weyl_proj]

theorem naturality {f g : ℂ → Spinor} {a : Spinor} {u : U} {k : ℂ}
    (hu : D.π u = ρ a) (ht : ρ (a * turn * a⁻¹) = ρ turn)
    (h : ∀ z, a * f z * a⁻¹ = g (k*z)) (z : ℂ) :
    u * root D ρ f z * u⁻¹ = root D ρ g (k*z) := by
  rw [root, D.conj_comm, hu, ← map_inv, ← map_mul, ← map_mul, ht, ← map_mul, ← map_mul,
    h, show k * (-z/2) = -(k*z)/2 by ring]
  rfl

theorem diag_upper {t : ℂ} (ht : t ≠ 0) (z : ℂ) :
    diag D ρ t * upper D ρ z * (diag D ρ t)⁻¹ = upper D ρ (t^2*z) :=
  naturality D ρ (diag_proj D ρ t) (by rw [H_turn ht]) (H_X ht) z

theorem diag_lower {t : ℂ} (ht : t ≠ 0) (z : ℂ) :
    diag D ρ t * lower D ρ z * (diag D ρ t)⁻¹ = lower D ρ (t⁻¹^2*z) :=
  naturality D ρ (diag_proj D ρ t) (by rw [H_turn ht]) (H_Y ht) z

theorem weyl_upper (even : ∀ a, ρ (-a) = ρ a) {t : ℂ} (ht : t ≠ 0) (z : ℂ) :
    weyl D ρ t * upper D ρ z * (weyl D ρ t)⁻¹ = lower D ρ (-(t⁻¹^2*z)) := by
  rw [← neg_mul]
  exact naturality D ρ (weyl_proj D ρ t) (by rw [W_turn ht, even])
    (fun u => by rw [W_X ht, neg_mul]) z

theorem diag_weyl {t : ℂ} (ht : t ≠ 0) (s : ℂ) :
    diag D ρ t * weyl D ρ s * (diag D ρ t)⁻¹ = weyl D ρ (t^2*s) := by
  have conj (u x y : U) : u * (x*y) * u⁻¹ = (u*x*u⁻¹) * (u*y*u⁻¹) := by group
  rw [weyl, conj, conj, diag_upper D ρ ht, diag_lower D ρ ht, weyl]
  rw [mul_inv, ← inv_pow, mul_neg]

/-- The lifted diagonal subgroup commutes. It is generated by a real
one-parameter subgroup and a periodic one. -/
theorem diag_comm [IsTopologicalGroup U] [T2Space U]
    (c : Continuous ρ) {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Commute (diag D ρ s) (diag D ρ t) := by
  let F := fun z => ρ (H (Complex.exp z))
  have add (a b : ℂ) : F (a+b) = F a * F b := by
    simp only [F, Complex.exp_add, H_mul (Complex.exp_ne_zero a) (Complex.exp_ne_zero b), map_mul]
  have cp (a b) : Commute (F a) (F b) := by
    change F a * F b = F b * F a
    rw [← add, ← add, add_comm]
  have cf : Continuous F := by
    apply c.comp
    have cw : Continuous (fun z => W (Complex.exp z)) :=
      ((continuous_X.comp Complex.continuous_exp).mul
        (continuous_Y.comp (Complex.continuous_exp.inv₀ Complex.exp_ne_zero).neg)).mul
          (continuous_X.comp Complex.continuous_exp)
    exact cw.mul continuous_const
  let r : ℝ → Q := fun x => F x
  let v : ℝ → ℂ := fun x => (x : ℂ) * (2 * Real.pi * Complex.I)
  let p : ℝ → Q := fun x => F (v x)
  have ar (x y : ℝ) : r (x+y) = r x * r y := by simp only [r, Complex.ofReal_add, add]
  have ap (x y : ℝ) : p (x+y) = p x * p y := by
    simp only [p, v, Complex.ofReal_add, add_mul, add]
  have cr : Continuous r := cf.comp Complex.continuous_ofReal
  have cc : Continuous p := cf.comp (by unfold v; fun_prop)
  have period : p 1 = 1 := by
    have he : H 1 = 1 := by
      apply mul_right_cancel (b := H 1)
      rw [← H_mul one_ne_zero one_ne_zero, one_mul, one_mul]
    simp [p,v,F,Complex.exp_two_pi_mul_I, he]
  have dec (z : ℂ) : F z = r z.re * p (z.im / (2 * Real.pi)) := by
    dsimp [r,p,v]
    rw [← add]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), Complex.re_add_im]
  have rc (x y) := D.line r cr ar x y
  have pc (x y) := D.line p cc ap x y
  have pr (x y) := D.circle p r cc ap ar (fun x y => cp _ _) period x y
  have rp (x y) : D.comm (r x) (p y) = 1 := by rw [← D.flip, pr, inv_one]
  have hb (x y a b : ℝ) : D.comm (r x * p y) (r a * p b) = 1 := by
    rw [D.mul_left _ _ _ ((cp (v y) a).mul_right (cp (v y) (v b))),
      D.mul_right _ _ _ (cp (v y) (v b)), D.mul_right _ _ _ (cp x (v b)),
      pc, pr, rp, rc, one_mul, one_mul]
  change diag D ρ s * diag D ρ t = diag D ρ t * diag D ρ s
  rw [← commutatorElement_eq_one_iff_mul_comm, ← D.comm_project, diag_proj, diag_proj]
  have he (z : ℂ) (hz : z ≠ 0) : ρ (H z) = F (Complex.log z) := by
    unfold F; rw [Complex.exp_log hz]
  rw [he s hs, he t ht, dec, dec]
  apply hb

theorem upper_zero : upper D ρ 0 = 1 := by
  apply mul_right_cancel (b := upper D ρ 0)
  rw [← upper_add, zero_add, one_mul]

theorem lower_zero : lower D ρ 0 = 1 := by
  apply mul_right_cancel (b := lower D ρ 0)
  rw [← lower_add, zero_add, one_mul]

theorem upper_neg (s : ℂ) : upper D ρ (-s) = (upper D ρ s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← upper_add, neg_add_cancel, upper_zero]

theorem lower_neg (s : ℂ) : lower D ρ (-s) = (lower D ρ s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← lower_add, neg_add_cancel, lower_zero]

theorem weyl_neg (s : ℂ) : weyl D ρ (-s) = (weyl D ρ s)⁻¹ := by
  simp only [weyl, upper_neg, inv_neg, neg_neg, lower_neg, mul_inv_rev, inv_inv, mul_assoc]

theorem diag_one : diag D ρ 1 = 1 := by rw [diag, weyl_neg, mul_inv_cancel]

theorem diag_w (s : ℂ) : diag D ρ s * weyl D ρ 1 = weyl D ρ s := by
  rw [diag, weyl_neg, inv_mul_cancel_right]

/-- Every nonzero complex number has a square root, so diagonal
commutativity removes the entire multiplicative defect. -/
theorem diag_mul [IsTopologicalGroup U] [T2Space U] (c : Continuous ρ)
    {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    diag D ρ (s*t) = diag D ρ s * diag D ρ t := by
  let a := Complex.exp (Complex.log s / 2)
  have h : a^2 = s := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hs]
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have ht' : diag D ρ a * weyl D ρ t * (diag D ρ a)⁻¹ = weyl D ρ (s*t) := by
    rw [diag_weyl D ρ ha, h]
  have h1 : diag D ρ a * weyl D ρ 1 * (diag D ρ a)⁻¹ = weyl D ρ s := by
    rw [diag_weyl D ρ ha, h, mul_one]
  have he : diag D ρ (s*t) = diag D ρ t * diag D ρ s := by
    rw [diag, ← ht', ← diag_w D ρ t, ← mul_assoc, (diag_comm D ρ c ha ht).eq]
    rw [mul_assoc (diag D ρ t), mul_assoc (diag D ρ t), h1, mul_assoc]
    rfl
  exact he.trans (diag_comm D ρ c ht hs).eq

end
end FromAxioms.SpinRootLift
