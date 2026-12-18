import Mathlib

/-!
# The AdS hyperboloid as a global time circle times Euclidean space
-/
namespace Theory.PoincareAdS
noncomputable section
open Set Real Filter
open scoped Topology

/-- n spatial coordinates along the boundary and a final embedding
direction w. The two timelike coordinates are stored as u + i v. -/
abbrev Along (n : ℕ) := Fin n → ℝ
abbrev Space (n : ℕ) := ℝ × Along n
abbrev Ambient (n : ℕ) := ℂ × Space n

variable {n : ℕ} {L : ℝ}

def squares (x : Along n) : ℝ := ∑ i, x i ^ 2
def spaceSq (x : Space n) : ℝ := x.1^2 + squares x.2
def quad (x : Ambient n) : ℝ := -‖x.1‖^2 + spaceSq x.2

def hyperboloid (n : ℕ) (L : ℝ) : Set (Ambient n) := {x | quad x = -L^2}

@[fun_prop] theorem continuous_squares : Continuous (squares (n := n)) := by
  unfold squares
  fun_prop

@[fun_prop] theorem continuous_spaceSq : Continuous (spaceSq (n := n)) := by
  unfold spaceSq
  fun_prop

@[fun_prop] theorem continuous_quad : Continuous (quad (n := n)) := by
  unfold quad
  fun_prop

theorem squares_nonneg (x : Along n) : 0 ≤ squares x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem space_nonneg (x : Space n) : 0 ≤ spaceSq x :=
  add_nonneg (sq_nonneg _) (squares_nonneg _)

def radius (L : ℝ) (x : Space n) := √(L^2 + spaceSq x)

@[fun_prop] theorem continuous_radius (L : ℝ) : Continuous (radius (n := n) L) := by
  unfold radius
  fun_prop

theorem radius_pos (h : 0 < L) (x : Space n) : 0 < radius L x :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (space_nonneg _))

theorem radius_sq (L : ℝ) (x : Space n) : radius L x ^ 2 = L^2 + spaceSq x :=
  sq_sqrt (add_nonneg (sq_nonneg _) (space_nonneg _))

theorem time_norm {x : Ambient n} (hx : x ∈ hyperboloid n L) : ‖x.1‖ = radius L x.2 := by
  change -‖x.1‖^2 + spaceSq x.2 = -L^2 at hx
  rw [radius, show L^2 + spaceSq x.2 = ‖x.1‖^2 by linarith, sqrt_sq (norm_nonneg _)]

def polar (L : ℝ) (x : Circle × Space n) : hyperboloid n L :=
  ⟨(radius L x.2 • (x.1:ℂ), x.2), by
    change -‖radius L x.2 • (x.1:ℂ)‖^2 + spaceSq x.2 = -L^2
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs, radius_sq]
    ring⟩

def angle (h : 0 < L) (x : hyperboloid n L) : Circle :=
  ⟨(radius L x.val.2)⁻¹ • x.val.1, by
    change (radius L x.val.2)⁻¹ • x.val.1 ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul, time_norm x.2, norm_inv, Real.norm_eq_abs,
      abs_of_pos (radius_pos h _), inv_mul_cancel₀ (radius_pos h _).ne']⟩

def globalChart (n : ℕ) (h : 0 < L) : Circle × Space n ≃ₜ hyperboloid n L where
  toFun := polar L
  invFun := fun x => (angle h x, x.val.2)
  left_inv := by
    rintro ⟨z,x⟩
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    exact inv_smul_smul₀ (radius_pos h x).ne' (z : ℂ)
  right_inv := by
    intro x
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact smul_inv_smul₀ (radius_pos h x.val.2).ne' x.val.1
  continuous_toFun := by unfold polar; fun_prop
  continuous_invFun := by
    have hn (x : hyperboloid n L) := (radius_pos h x.val.2).ne'
    unfold angle
    fun_prop (disch := exact hn _)
abbrev Unwrapped (n : ℕ) := ℝ × Space n

def wind (p : Unwrapped n) : Circle × Space n := (Circle.exp p.1, p.2)

theorem wind_onto : Function.Surjective (wind (n := n)) := by
  rintro ⟨z,x⟩
  exact ⟨((z:ℂ).arg,x),Prod.ext (Circle.exp_arg z) rfl⟩

theorem wind_fibers (x y : Unwrapped n) :
    wind x = wind y ↔ y + -x ∈ AddSubgroup.zmultiples ((2*π,0) : Unwrapped n) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h.symm)
    refine ⟨j, Prod.ext ?_ ?_⟩
    · change j • (2*π) = y.1 + -x.1
      rw [zsmul_eq_mul]
      change y.1 = x.1 + j * (2*π) at hj
      linarith
    · change j • (0 : Space n) = y.2 + -x.2
      rw [smul_zero, show y.2 = x.2 from congrArg (fun a : Circle × Space n => a.2) h.symm,add_neg_cancel]
  · rintro ⟨j,h⟩
    have h₁ : j • (2*π) = y.1 + -x.1 := congrArg Prod.fst h
    have h₂ : j • (0: Space n) = y.2 + -x.2 := congrArg Prod.snd h
    rw [zsmul_eq_mul] at h₁
    rw [smul_zero, ← sub_eq_add_neg, eq_comm, sub_eq_zero] at h₂
    exact Prod.ext (Circle.exp_eq_exp.mpr ⟨j,by linarith⟩).symm h₂.symm

theorem wind_covering : IsCoveringMap (wind (n := n)) := by
  have ho : IsOpenMap (wind (n := n)) :=
    Circle.isCoveringMap_exp.isOpenMap.prodMap (show IsOpenMap (id : Space n → Space n) by
      intro s h; simpa using h)
  have hc : Continuous (wind (n := n)) :=
    Circle.isCoveringMap_exp.continuous.prodMap continuous_id
  exact ((ho.isQuotientMap hc wind_onto).isAddQuotientCoveringMap_of_addSubgroup
    (AddSubgroup.zmultiples ((2*π,0) : Unwrapped n))
    ⟨NormedSpace.discreteTopology_zmultiples _⟩ (fun {x y} => wind_fibers x y)).isCoveringMap

def projection (n : ℕ) (h : 0 < L) := globalChart n h ∘ wind

theorem universal (n : ℕ) (h : 0 < L) :
    IsCoveringMap (projection n h) ∧ Function.Surjective (projection n h) ∧
      SimplyConnectedSpace (Unwrapped n) :=
  ⟨wind_covering.homeomorph_comp (globalChart n h), (globalChart n h).surjective.comp wind_onto,
    inferInstance⟩

theorem time_periods (h : 0 < L) (x y : Unwrapped n) :
    projection n h x = projection n h y ↔ x.2 = y.2 ∧ ∃ j : ℤ, x.1 = y.1 + j * (2*π) := by
  rw [projection, Function.comp_apply, Function.comp_apply, (globalChart n h).injective.eq_iff,
    wind, wind, Prod.mk.injEq, Circle.exp_eq_exp, and_comm]

theorem global_time (h : 0 < L) (x : Unwrapped n) :
    (projection n h x).val.1.re = radius L x.2 * cos x.1 ∧
    (projection n h x).val.1.im = radius L x.2 * sin x.1 := by
  simp [projection,globalChart,polar,wind, Circle.coe_exp]


end
end Theory.PoincareAdS
