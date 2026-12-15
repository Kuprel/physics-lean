import FromAxioms.KruskalCausal

/-!
# Future null infinity of each Schwarzschild end

The outgoing chart uses retarded time −2R log(−U) on the right, and
−2R log(−V) on the left. Finite retarded time corresponds to a finite
strictly negative value of that null coordinate. The inverse radius is
a defining coordinate at infinity. Multiplication by its square leaves
a smooth nondegenerate metric with a null boundary.
-/

namespace FromAxioms.NullInfinity
noncomputable section
open Set Real Filter Topology KruskalRadius KruskalMetric KruskalCausal
open scoped ContDiff

/-- The rescaled outgoing line element in (retarded time, inverse radius).
The last argument is the squared angular speed. -/
def compactLine (R ρ t d w : ℝ) := -ρ^2 * (1-R*ρ) * t^2 + 2*t*d + w

theorem conformal (R r t d w : ℝ) (hr : 0 < r) :
    (r⁻¹)^2 * (-(1 - R/r) * t^2 - 2*t*d + r^2*w) =
      compactLine R r⁻¹ t (-(r⁻¹)^2*d) w := by
  unfold compactLine
  field_simp
  ring

theorem smooth (R t d w : ℝ) : ContDiff ℝ ∞ (fun ρ => compactLine R ρ t d w) := by
  unfold compactLine
  fun_prop

theorem null_boundary (R t d w : ℝ) :
    compactLine R 0 t d w = 2*t*d + w ∧ compactLine R 0 t 0 0 = 0 := by
  simp [compactLine]

/-- Right end when b = true, left end when b = false. -/
def ret (b : Bool) (z : Plane) := if b then z.1 else z.2
def direction (b : Bool) : Plane := if b then (0,1) else (1,0)

theorem ret_mono (b : Bool) : Monotone (ret b) := by
  intro z w h
  cases b
  · exact h.2
  · exact h.1

def Arrives (R : ℝ) (b : Bool) (γ : ℝ → Event) : Prop :=
  (∃ u : ℝ, u < 0 ∧ Tendsto (fun t => ret b (γ t).1) atTop (𝓝 u)) ∧
  Tendsto (fun t => radius R (γ t).1) atTop atTop ∧
  ∃ n : Direction, Tendsto (fun t => (γ t).2) atTop (𝓝 n)

def FutureCurve (R : ℝ) (γ : ℝ → Event) : Prop :=
  ContinuousOn γ (Ici 0) ∧ (∀ t, 0 ≤ t → (γ t).1 ∈ region) ∧
  ∀ s t, 0 ≤ s → s ≤ t → Reach R (γ s) (γ t)

def past (R : ℝ) (b : Bool) : Set Event :=
  {p | ∃ γ, γ 0 = p ∧ FutureCurve R γ ∧ Arrives R b γ}

theorem unbounded {z : ℝ → Plane} {R : ℝ} (hR : 0 < R)
    (hd : ∀ᶠ t in atTop, z t ∈ region) (ha : Tendsto (fun t => argument (z t)) atTop atTop) :
    Tendsto (fun t => radius R (z t)) atTop atTop := by
  apply Tendsto.const_mul_atTop hR
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [hd, ha.eventually (eventually_ge_atTop (relation (max m 0)))] with t ht h
  apply (le_max_left m 0).trans
  apply (increasing.le_iff_le (le_max_right m 0) (positive ht).le).mp
  rwa [show relation (scale (z t)) = _ from equation ht]

variable {p : Event} {b : Bool} {R : ℝ}

theorem along (p : Event) (b : Bool) (t : ℝ) :
    argument (ray p (direction b) t).1 = argument p.1 + (-ret b p.1) * t := by
  cases b <;> simp [ray, argument, direction, ret] <;> ring

theorem outgoing (hR : 0 < R) (hp : p.1 ∈ region) (hn : ret b p.1 < 0) :
    FutureCurve R (ray p (direction b)) ∧ Arrives R b (ray p (direction b)) := by
  have hd (t : ℝ) (ht : 0 ≤ t) : (ray p (direction b) t).1 ∈ region := by
    have h := (argument_gt hp).trans_le (le_add_of_nonneg_right
      (mul_nonneg (neg_pos.mpr hn).le ht))
    rw [← along] at h
    exact neg_lt_neg_iff.mp h
  have ha : Tendsto (fun t => argument (ray p (direction b) t).1) atTop atTop := by
    simp_rw [along]
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_ge_atTop ((x - argument p.1) / -ret b p.1)] with t ht
    linarith [(div_le_iff₀ (neg_pos.mpr hn)).mp ht]
  refine ⟨⟨by unfold ray; fun_prop, hd, ?_⟩,
    ⟨ret b p.1,hn,?_⟩, unbounded hR (Eventually.mono (eventually_ge_atTop 0) hd) ha,
    p.2, tendsto_const_nhds⟩
  · intro s t hs hst
    apply (same_angle (p := ray p (direction b) s) (q := ray p (direction b) t)
      hR (hd s hs) (hd t (hs.trans hst)) rfl).mpr
    cases b <;> constructor <;> simp [ray, direction, hst]
  · cases b <;> simp [ray, ret, direction]

theorem escapes (hR : 0 < R) : p ∈ past R b ↔ p.1 ∈ region ∧ ret b p.1 < 0 := by
  constructor
  · rintro ⟨γ, rfl, ⟨_,hd,hf⟩, ⟨u,hu,ht⟩, _⟩
    refine ⟨hd 0 le_rfl, lt_of_le_of_lt (ge_of_tendsto ht ?_) hu⟩
    filter_upwards [eventually_ge_atTop 0] with t h
    exact ret_mono b (causal hR (hf 0 t le_rfl h))
  · rintro ⟨hp,hn⟩
    exact ⟨ray p (direction b), by simp [ray], outgoing hR hp hn⟩

open KruskalChart

/-- The compact metric comes from the same global line element.
Retarded time is minus the advanced time of the swapped chart. -/
theorem outgoing_metric (hR : 0 < R) {z : Plane} (hz : z ∈ region) (hu : z.1 < 0)
    (X : Plane) (s θ φ : ℝ) :
    (radius R z)⁻¹ ^ 2 * line R z X (θ^2 + s^2 * φ^2) =
      compactLine R (radius R z)⁻¹ (-(velocity R z.swap X.swap).1)
        (-((radius R z)⁻¹)^2 * (velocity R z.swap X.swap).2) (θ^2 + s^2 * φ^2) := by
  have hd : z.swap ∈ region := by
    change z.2 * z.1 < 1
    rw [mul_comm]
    exact hz
  have hi := isometry hR hd hu.ne X.swap s θ φ
  have hrs : radius R z.swap = radius R z := by simp [radius, scale, argument, mul_comm]
  rw [KruskalMetric.swap, Schwarzschild.form_eq, hrs] at hi
  have hr := (coefficients hR hz).2.2.2
  rw [← hi, ← conformal _ _ _ _ _ hr]
  simp [Schwarzschild.lapse, div_eq_mul_inv, hr.ne']
  ring

theorem chart_limit {γ : ℝ → Event} (h : Arrives R b γ) :
    (∃ q, Tendsto (fun t => -(2*R) * log (ret b (γ t).1)) atTop (𝓝 q)) ∧
      Tendsto (fun t => (radius R (γ t).1)⁻¹) atTop (𝓝[>] 0) := by
  obtain ⟨⟨u,hu,ht⟩,hr,_⟩ := h
  exact ⟨⟨_, (ht.log hu.ne).const_mul _⟩, tendsto_inv_atTop_nhdsGT_zero.comp hr⟩

end
end FromAxioms.NullInfinity
