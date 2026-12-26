import math.Curvature

/-!
# Anti-de Sitter space in any dimension

Use r = -log z on the Poincaré patch. In d + 1 dimensions the metric is

    L² (dr² + exp(2r) ηᵢⱼ dxⁱ dxʲ).

The first calculation works for any constant nondegenerate flat boundary metric η,
including a null coordinate basis. We compute the connection and every component of
the curvature. The second calculation realizes the Lorentzian solution as smooth
functions with ordinary coordinate derivatives on all of ℝ^(d+1).

The sign of curvature is the one in `Curvature.lean`. The statements are local to the
patch and do not require boundary conditions or a conjectured field theory dual.
-/

namespace Theory.AntiDeSitter

open Matrix hiding scalar
open Theory.Curvature

variable {A : Type*} [CommRing A] {n d : ℕ}

/-! ## Contracting the curvature -/

section Contraction

variable [Algebra ℝ A]
variable (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
variable (g gi : Matrix (Fin n) (Fin n) A)

omit [Algebra ℝ A] in
/-- The trace of the metric with its inverse counts the coordinates. -/
theorem metric_contraction (hg : gᵀ = g) (hi : g * gi = 1) :
    ∑ b, ∑ e, gi b e * g b e = (n : A) := by
  have hs : ∀ b e, g b e = g e b := fun b e => congrFun (congrFun hg e) b
  have hrow : ∀ b, ∑ e, gi b e * g b e = 1 := by
    intro b
    conv_lhs => enter [2, e]; rw [hs b e]
    rw [← Matrix.mul_apply, inverse_left g gi hi, Matrix.one_apply_eq]
  simp [hrow]

/-- For an Einstein metric, the scalar curvature is the dimension times the coefficient. -/
theorem scalar_of_ricci (k : ℝ) (hg : gᵀ = g) (hi : g * gi = 1)
    (hr : ricci δ Γ = k • g) :
    scalar δ Γ gi = algebraMap ℝ A (k * n) := by
  simp only [scalar, hr, Matrix.smul_apply, mul_smul_comm, ← Finset.smul_sum]
  rw [metric_contraction g gi hg hi, Algebra.smul_def, map_mul, map_natCast]

/-- The vacuum equation, using the project's Einstein tensor and a real cosmological
constant. This implication also applies to black hole coordinates. -/
theorem vacuum_of_ricci (k Λ : ℝ) (hg : gᵀ = g) (hi : g * gi = 1)
    (hr : ricci δ Γ = k • g) (hΛ : Λ = k * ((n : ℝ) / 2 - 1)) :
    einstein δ Γ g gi + Λ • g = 0 := by
  rw [einstein, scalar_of_ricci δ Γ g gi k hg hi hr, hr, smul_assoc, algebraMap_smul,
    smul_smul, ← sub_smul, ← add_smul, hΛ]
  rw [show k - 1 / 2 * (k * n) + k * ((n : ℝ) / 2 - 1) = 0 by ring, zero_smul]

/-- In constant curvature the contraction leaves n - 1 terms. -/
theorem ricci_of_curvature (k : ℝ)
    (h : ∀ a b c e, curvature δ Γ c e a b =
      k • ((if a = c then g e b else 0) - (if a = e then g c b else 0))) (hg : gᵀ = g) :
    ricci δ Γ = (k * ((n : ℝ) - 1)) • g := by
  ext b e
  have hs : g e b = g b e := congrFun (congrFun hg b) e
  simp only [ricci, h, ite_true, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq',
    Finset.mem_univ, hs, Matrix.smul_apply]
  rw [mul_smul, sub_smul, one_smul, Nat.cast_smul_eq_nsmul]

end Contraction

/-! ## Logarithmic radial coordinates -/

/-- Adjoin the radial entry 1 and zero mixed entries. Coordinate zero is radial. -/
def radial (h : Matrix (Fin d) (Fin d) A) : Matrix (Fin (d + 1)) (Fin (d + 1)) A :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun a => Fin.cases 0 (fun b => h a b) j) i

/-- The only nonzero symbols are Γʳᵢⱼ = -hᵢⱼ and Γⁱᵣⱼ = Γⁱⱼᵣ = δⁱⱼ. -/
def connection (h : Matrix (Fin d) (Fin d) A) (c : Fin (d + 1)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) A :=
  Matrix.of fun a b => Fin.cases
    (Fin.cases 0 (fun i => Fin.cases 0 (fun j => if i = j then 1 else 0) b) a)
    (fun k => Fin.cases (Fin.cases 0 (fun j => -h k j) b)
      (fun i => Fin.cases (if i = k then 1 else 0) (fun _ => 0) b) a) c

variable (h h' : Matrix (Fin d) (Fin d) A)

theorem radial_symm (hs : hᵀ = h) : (radial h)ᵀ = radial h := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [radial]
  exact congrFun (congrFun hs _) _

theorem radial_inverse (hi : h * h' = 1) : radial h * radial h' = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [radial, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Ne.symm (Fin.succ_ne_zero _)]
  rw [← Matrix.mul_apply, hi, Matrix.one_apply]

theorem connection_torsion_free (hs : hᵀ = h) : TorsionFree (connection h) := by
  intro c a b
  cases c using Fin.cases <;> cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [connection]
  exact congrFun (congrFun hs _) _ |>.symm

variable [Algebra ℝ A]
variable (δ : Fin (d + 1) → Derivation ℝ A A)

/-- Differential conditions satisfied by h = exp(2r) η. -/
structure Warp : Prop where
  symm : hᵀ = h
  dr : ∀ i j, δ 0 (h i j) = 2 * h i j
  dx : ∀ k i j, δ (Fin.succ k) (h i j) = 0

theorem radial_compatible (hw : Warp h δ) : Compatible δ (connection h) (radial h) := by
  have hs : ∀ i j, h j i = h i j := fun i j => congrFun (congrFun hw.symm i) j
  intro c
  ext a b
  cases c using Fin.cases <;> cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [connection, radial, Matrix.mul_apply, Fin.sum_univ_succ, hw.dr, hw.dx,
      two_mul, ite_mul, mul_ite, hs, Function.swap]

/-- Every component of the Riemann tensor, before contraction. -/
theorem radial_curvature (hw : Warp h δ) (a b c e : Fin (d + 1)) :
    curvature δ (connection h) c e a b =
      (if a = e then radial h c b else 0) - (if a = c then radial h e b else 0) := by
  have hs : ∀ i j, h j i = h i j := fun i j => congrFun (congrFun hw.symm i) j
  have hd : ∀ (i j : Fin d) k, δ k (if i = j then 1 else 0) = 0 := by
    intro i j k
    split <;> simp
  cases a using Fin.cases <;> cases b using Fin.cases <;> cases c using Fin.cases <;>
    cases e using Fin.cases <;>
    simp [curvature, connection, radial, Matrix.mul_apply, Fin.sum_univ_succ,
      hw.dr, hw.dx, hd, ite_mul, mul_ite, hs, Ne.symm (Fin.succ_ne_zero _)] <;> ring

/-- Restore the curvature radius. -/
def metric (L : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) A :=
  L ^ 2 • radial h

/-- Here h' is the inverse of the boundary block including the warp factor. -/
noncomputable def inverseMetric (L : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) A :=
  (1 / L ^ 2) • radial h'

theorem metric_symm (hs : hᵀ = h) (L : ℝ) : (metric h L)ᵀ = metric h L := by
  rw [metric, Matrix.transpose_smul, radial_symm h hs]

theorem metric_inverse (hi : h * h' = 1) {L : ℝ} (hL : L ≠ 0) :
    metric h L * inverseMetric h' L = 1 := by
  rw [metric, inverseMetric, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    radial_inverse h h' hi, show L ^ 2 * (1 / L ^ 2) = (1 : ℝ) by field_simp, one_smul]

theorem metric_compatible (hw : Warp h δ) (L : ℝ) :
    Compatible δ (connection h) (metric h L) := by
  intro c
  rw [metric, dMat_smul_real, radial_compatible h δ hw c, Matrix.mul_smul,
    Matrix.smul_mul, smul_add]

theorem metric_connection (hw : Warp h δ) (hi : h * h' = 1) {L : ℝ} (hL : L ≠ 0) :
    leviCivita δ (metric h L) (inverseMetric h' L) = connection h := by
  funext c
  exact (leviCivita_unique δ (connection h) _ _ (metric_symm h hw.symm L)
    (metric_inverse h h' hi hL) (connection_torsion_free h hw.symm)
    (metric_compatible h δ hw L) c).symm

/-- Constant curvature -1/L², for the Levi-Civita connection of the actual metric. -/
theorem constant_curvature (hw : Warp h δ) (hi : h * h' = 1) {L : ℝ} (hL : L ≠ 0)
    (a b c e : Fin (d + 1)) :
    curvature δ (leviCivita δ (metric h L) (inverseMetric h' L)) c e a b =
      (-1 / L ^ 2) • ((if a = c then metric h L e b else 0) -
        (if a = e then metric h L c b else 0)) := by
  rw [metric_connection h h' δ hw hi hL, radial_curvature h δ hw, metric]
  simp only [Matrix.smul_apply, smul_sub, smul_ite, smul_zero, smul_smul,
    show -1 / L ^ 2 * L ^ 2 = (-1 : ℝ) by field_simp, neg_one_smul]
  split_ifs <;> abel

theorem ads_ricci (hw : Warp h δ) (hi : h * h' = 1) {L : ℝ} (hL : L ≠ 0) :
    ricci δ (leviCivita δ (metric h L) (inverseMetric h' L)) =
      (-(d : ℝ) / L ^ 2) • metric h L := by
  rw [ricci_of_curvature δ _ _ _ (constant_curvature h h' δ hw hi hL)
    (metric_symm h hw.symm L)]
  congr 1
  push_cast
  ring

theorem ads_scalar (hw : Warp h δ) (hi : h * h' = 1) {L : ℝ} (hL : L ≠ 0) :
    scalar δ (leviCivita δ (metric h L) (inverseMetric h' L)) (inverseMetric h' L) =
      algebraMap ℝ A (-((d : ℝ) * (d + 1)) / L ^ 2) := by
  rw [scalar_of_ricci δ _ _ _ _ (metric_symm h hw.symm L)
    (metric_inverse h h' hi hL) (ads_ricci h h' δ hw hi hL)]
  congr 1
  push_cast
  ring

/-- The cosmological constant is negative in spacetime dimension at least three. -/
noncomputable def cosmological (d : ℕ) (L : ℝ) : ℝ :=
  -((d : ℝ) * (d - 1)) / (2 * L ^ 2)

theorem cosmological_neg (hd : 2 ≤ d) {L : ℝ} (hL : L ≠ 0) : cosmological d L < 0 := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast Nat.lt_of_succ_le hd
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by linarith) (by linarith)))
    (by positivity)

theorem ads_einstein (hw : Warp h δ) (hi : h * h' = 1) {L : ℝ} (hL : L ≠ 0) :
    einstein δ (leviCivita δ (metric h L) (inverseMetric h' L)) (metric h L)
      (inverseMetric h' L) + cosmological d L • metric h L = 0 := by
  apply vacuum_of_ricci δ _ _ _ _ _ (metric_symm h hw.symm L)
    (metric_inverse h h' hi hL) (ads_ricci h h' δ hw hi hL)
  unfold cosmological
  push_cast
  ring

/-! ## A smooth Lorentzian patch -/

open scoped ContDiff

/-- The coordinate functions. -/
def coord (i : Fin n) : SmoothFn n :=
  ⟨fun x => x i, by change ContDiff ℝ ∞ (fun x : Fin n → ℝ => x i); fun_prop⟩

theorem coord_deriv (i j : Fin n) :
    smoothD n j (coord i) = if i = j then 1 else 0 := by
  apply Subtype.ext
  funext x
  rw [smoothD_apply]
  change fderiv ℝ (fun y : Fin n → ℝ => y i) x (Pi.single j 1) = _
  rw [(hasFDerivAt_apply i x (𝕜 := ℝ)).fderiv]
  split <;> simp_all

/-- A radial exponential. The parameter can also be a scalar field exponent. -/
noncomputable def expCoord (i : Fin n) (a : ℝ) : SmoothFn n :=
  ⟨fun x => Real.exp (a * x i), by
    change ContDiff ℝ ∞ (fun x : Fin n → ℝ => Real.exp (a * x i))
    fun_prop⟩

theorem expCoord_deriv (i j : Fin n) (a : ℝ) :
    smoothD n j (expCoord i a) = if i = j then a • expCoord i a else 0 := by
  apply Subtype.ext
  funext x
  rw [smoothD_apply]
  change fderiv ℝ (fun y : Fin n → ℝ => Real.exp (a * y i)) x (Pi.single j 1) = _
  rw [((hasFDerivAt_apply i x (𝕜 := ℝ)).const_mul a).exp.fderiv]
  split <;> simp_all [expCoord, mul_comm]

theorem expCoord_mul (i : Fin n) (a b : ℝ) :
    expCoord i a * expCoord i b = expCoord i (a + b) := by
  apply Subtype.ext
  funext x
  simp [expCoord, add_mul, Real.exp_add]

theorem expCoord_inverse (i : Fin n) (a : ℝ) :
    expCoord i a * expCoord i (-a) = 1 := by
  rw [expCoord_mul, add_neg_cancel]
  apply Subtype.ext
  funext x
  simp [expCoord]

/-- One negative time direction, then spacelike coordinates. -/
def minkowski (d : ℕ) (w : A) : Matrix (Fin d) (Fin d) A :=
  Matrix.diagonal fun i => if i.val = 0 then -w else w

omit [Algebra ℝ A] in
theorem minkowski_symm (w : A) : (minkowski d w)ᵀ = minkowski d w :=
  Matrix.diagonal_transpose _

omit [Algebra ℝ A] in
theorem minkowski_inverse {w w' : A} (hi : w * w' = 1) :
    minkowski d w * minkowski d w' = 1 := by
  rw [minkowski, minkowski, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp [hi]

theorem minkowski_warp {w : A} (hr : δ 0 w = 2 * w) (hx : ∀ i, δ (Fin.succ i) w = 0) :
    Warp (minkowski d w) δ := by
  refine ⟨minkowski_symm w, ?_, ?_⟩
  · intro i j
    simp only [minkowski, Matrix.diagonal_apply]
    split_ifs <;> simp [hr]
  · intro k i j
    simp only [minkowski, Matrix.diagonal_apply]
    split_ifs <;> simp [hx]

/-- The Poincaré metric on the patch with r ranging over the whole real line. -/
noncomputable def ads (d : ℕ) (L : ℝ) :=
  metric (minkowski d (expCoord (0 : Fin (d + 1)) 2)) L

noncomputable def adsInv (d : ℕ) (L : ℝ) :=
  inverseMetric (minkowski d (expCoord (0 : Fin (d + 1)) (-2))) L

theorem smooth_warp (d : ℕ) :
    Warp (minkowski d (expCoord 0 2)) (smoothD (d + 1)) := by
  apply minkowski_warp
  · rw [expCoord_deriv, ite_eq_left rfl, two_smul, two_mul]
  · intro i
    rw [expCoord_deriv, ite_eq_right (Fin.succ_ne_zero i).symm]

theorem smooth_inverse (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    ads d L * adsInv d L = 1 :=
  metric_inverse _ _ (minkowski_inverse (expCoord_inverse 0 2)) hL

/-- No hypothesis on derivatives or on a putative connection is needed here. -/
theorem smooth_ads_curvature (d : ℕ) {L : ℝ} (hL : L ≠ 0) (a b c e : Fin (d + 1)) :
    curvature (smoothD (d + 1)) (leviCivita (smoothD (d + 1)) (ads d L) (adsInv d L))
      c e a b = (-1 / L ^ 2) • ((if a = c then ads d L e b else 0) -
        (if a = e then ads d L c b else 0)) :=
  constant_curvature _ _ _ (smooth_warp d) (minkowski_inverse (expCoord_inverse 0 2))
    hL a b c e

theorem smooth_ads_ricci (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    ricci (smoothD (d + 1)) (leviCivita (smoothD (d + 1)) (ads d L) (adsInv d L)) =
      (-(d : ℝ) / L ^ 2) • ads d L :=
  ads_ricci _ _ _ (smooth_warp d) (minkowski_inverse (expCoord_inverse 0 2)) hL

theorem smooth_ads_einstein (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    einstein (smoothD (d + 1)) (leviCivita (smoothD (d + 1)) (ads d L) (adsInv d L))
      (ads d L) (adsInv d L) + cosmological d L • ads d L = 0 :=
  ads_einstein _ _ _ (smooth_warp d) (minkowski_inverse (expCoord_inverse 0 2)) hL

/-- In three dimensions Λ = -1/L². -/
theorem ads_three {L : ℝ} (hL : L ≠ 0) :
    einstein (smoothD 3) (leviCivita (smoothD 3) (ads 2 L) (adsInv 2 L))
      (ads 2 L) (adsInv 2 L) + (-1 / L ^ 2) • ads 2 L = 0 := by
  rw [show -1 / L ^ 2 = cosmological 2 L by unfold cosmological; norm_num; ring]
  exact smooth_ads_einstein 2 hL

end Theory.AntiDeSitter
