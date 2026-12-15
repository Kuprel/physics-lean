import FromAxioms.GravityActionLinks
import FromAxioms.AreaCapacity

/-!
# Information capacity in a spherical patch with positive cosmological term

The angular component of the sourced field equation controls the radial
change of the mass after subtracting the cosmological contribution. A
nonnegative source and nonnegative interior mass bound the area of any
zero of the lapse. An admissible code at such a surface obeys the de
Sitter count. Both the matter source and the geometry may depend on the
code. A route from arbitrary cosmological observations to an admissible
sheet or capture experiment remains a physical input.
-/
namespace FromAxioms.CosmologicalPatch
open Matrix Curvature SphericalVacuum Schwarzschild GravityActionLinks PalatiniVariation
open AreaCapacity Set
noncomputable section

section Trace
variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem reverse (δ : Fin 4 → Derivation ℝ A A) (Γ : Fin 4 → Mat A)
    (g gi T : Mat A) (hg : gᵀ = g) (hi : g * gi = 1) (Λ : A)
    (eq : einstein δ Γ g gi + Λ • g = T) :
    ricci δ Γ = T + (Λ - (1/2 : ℝ) • (gi * T).trace) • g := by
  let b := (1/2 : ℝ) • Curvature.scalar δ Γ gi
  let c := b - Λ
  have hr : ricci δ Γ = T + c • g := by
    rw [← eq,einstein,sub_smul]
    change _ = _ - b • g + _ + (b • g - _)
    abel
  have hb : b + b = Curvature.scalar δ Γ gi := by
    unfold b
    rw [← add_smul]
    norm_num
  rw [Curvature.scalar,sum_inverse_eq_trace gi (inverse_symm _ _ hg hi),hr,
    Matrix.mul_add,Matrix.mul_smul,inverse_left g gi hi,trace_add,trace_smul,
    trace_one,smul_eq_mul] at hb
  norm_num at hb
  have ht : (1/2 : ℝ) • (gi*T).trace + (1/2 : ℝ) • (gi*T).trace = (gi*T).trace := by
    rw [← add_smul]
    norm_num
  have he : c = Λ - (1/2 : ℝ) • (gi*T).trace := by
    unfold c at hb ⊢
    apply (smul_right_injective A (show (2:ℝ) ≠ 0 by norm_num))
    dsimp only
    rw [two_smul,two_smul]
    linear_combination -hb + ht
  rw [hr,he]

def excess (f r L : A) := r*(1-f) - L*r^3

theorem balance (δ : Fin 4 → Derivation ℝ A A) (f q r u s co v L : A)
    (hc : Chart 0 r u s co v δ) (hf : ∀ i, δ i f = if i = 1 then 2*q else 0)
    (hl : δ 1 L = 0) (T : Mat A)
    (eq : einstein δ (leviCivita δ (metricF f r s) (inverseF f u v))
      (metricF f r s) (inverseF f u v) + (3*L) • metricF f r s = T) :
    δ 1 (excess f r L) =
      T 2 2 - ((1/2 : ℝ) • (inverseF f u v * T).trace) * r^2 := by
  have he := reverse δ _ _ _ T (metric_symmetry ..)
    (SphericalVacuum.inverse _ _ _ _ _ hc.radius_unit hc.sine_unit) _ eq
  rw [connection δ f q r u s co v hc hf] at he
  have hx := angular δ f q r u s co v hc hf
  rw [he,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hx
  change T 2 2 + _ * r^2 = _ at hx
  simp only [excess,Derivation.leibniz,Derivation.leibniz_pow,hc.radius,hl,hf,
    map_sub,Derivation.map_one_eq_zero,ite_true,smul_eq_mul]
  linear_combination -hx

end Trace

abbrev Point := Fin 4 → ℝ
def ray (x : Point) (t : ℝ) := x + t • Pi.single 1 1

theorem outward (m : SmoothFn 4) (x : Point) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, 0 ≤ (frame 1 m).val (ray x t)) :
    m.val x ≤ m.val (ray x b) := by
  have hd (t : ℝ) : HasDerivAt (m.val ∘ ray x) ((smoothD 4 1 m).val (ray x t)) t := by
    have hr : HasDerivAt (ray x) (Pi.single 1 1) t := by
      simpa only [ray,one_smul] using! (((hasDerivAt_id' t).smul_const
        (Pi.single 1 1 : Point)).const_add x)
    exact (smooth_differentiable m (ray x t)).hasFDerivAt.comp_hasDerivAt t hr
  have hm : MonotoneOn (m.val ∘ ray x) (Icc 0 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    have he := h t (interior_subset ht)
    rw [frame_apply] at he
    have hp : 0 < (scale 1).val (ray x t) := Real.exp_pos _
    exact nonneg_of_mul_nonneg_right he hp
  have hz := hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  simpa [Function.comp_apply,ray] using hz

abbrev constant (y : ℝ) := algebraMap ℝ (SmoothFn 4) y

def source (F : SmoothFn 4) (T : Mat (SmoothFn 4)) :=
  T 2 2 - ((1/2 : ℝ) • (inverseF F U coshFn * T).trace) * R^2

/-- The coupling is included in T. Nonnegativity is imposed on the
trace-reversed angular source along the actual interior segment. -/
structure Patch (H : ℝ) where
  F : SmoothFn 4
  Q : SmoothFn 4
  T : Mat (SmoothFn 4)
  symm : Tᵀ = T
  x : Point
  b : ℝ
  length : 0 ≤ b
  radial : ∀ i, frame i F = if i = 1 then 2*Q else 0
  action : Stationary frame (leviCivita frame (metricF F R sine) (inverseF F U coshFn))
    (metricF F R sine) (inverseF F U coshFn) vol (3 * constant (H^2)) 1 T
  inner : 0 ≤ (excess F R (constant (H^2))).val x
  energy : ∀ t ∈ Icc 0 b, 0 ≤ (source F T).val (ray x t)
  horizon : F.val (ray x b) = 0

variable {H G h : ℝ}

def radius (P : Patch H) := R.val (ray P.x P.b)

theorem radius_sq (P : Patch H) : H^2 * radius P ^ 2 ≤ 1 := by
  have hc : Chart 0 R U sine cosine coshFn frame := by
    simpa [constFn,R,U] using ingoing_smooth_chart 0
  have hg := metric_symmetry P.F R sine
  have hi := SphericalVacuum.inverse P.F R U sine coshFn hc.radius_unit hc.sine_unit
  have he := (equation _ _ _ _ _ frame_commuting hg hi (leviCivita_torsion_free _ _ _ hg)
    (leviCivita_compatible _ _ _ hg hi) vol_unit (volume _ _ P.radial) _ _ _ P.symm).mp P.action
  rw [one_smul] at he
  have hm := balance frame P.F P.Q R U sine cosine coshFn (constant (H^2))
    hc P.radial (Derivation.map_algebraMap _ _) P.T he
  have hp := P.inner.trans (outward _ _ P.length (by rw [hm]; exact P.energy))
  change 0 ≤ R.val (ray P.x P.b) * (1 - P.F.val (ray P.x P.b)) -
    H^2 * (R.val (ray P.x P.b))^3 at hp
  rw [P.horizon,sub_zero,mul_one] at hp
  have hu : 0 < radius P := Real.exp_pos _
  apply le_of_mul_le_mul_left _ hu
  unfold radius
  linarith

/-- The code need only be readable in a patch of its own. Different
message counts can change the stress, radius and lapse. -/
theorem count (P : Patch H) (hg : 0 < G) (hh : 0 < h) (hH : 0 < H)
    (D : Region) (adm : Admissible D G h (4 * Real.pi * radius P ^ 2))
    {n : ℕ} (hn : 0 < n) (hr : D.reads n) :
    Real.log n ≤ Real.pi / (G * h * H^2) := by
  obtain ⟨m,hm,he⟩ := area_limited_information hg hh adm
  have ha : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m from hm.2 hr)
  have hl := (Real.log_le_iff_le_exp (show 0 < (n:ℝ) by positivity)).mpr (ha.trans he)
  apply hl.trans
  field_simp
  simpa only [mul_comm (radius P ^ 2)] using radius_sq P

def readable (G h H : ℝ) (n : ℕ) :=
  ∃ (P : Patch H) (D : Region),
    Admissible D G h (4 * Real.pi * radius P ^ 2) ∧ D.reads n

theorem horizon_limit (G h H : ℝ) :
    0 < G → 0 < h → 0 < H → ∀ n, 0 < n → readable G h H n →
      Real.log n ≤ Real.pi / (G * h * H^2) := by
  rintro hg hh hH n hn ⟨P,D,ha,hr⟩
  exact count P hg hh hH D ha hn hr

theorem bits (hg : 0 < G) (hh : 0 < h) (hH : 0 < H) {b : ℕ}
    (hr : readable G h H (2 ^ b)) :
    (b:ℝ) * Real.log 2 ≤ Real.pi / (G * h * H^2) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using
    horizon_limit G h H hg hh hH (2^b) (by positivity) hr

end
end FromAxioms.CosmologicalPatch
