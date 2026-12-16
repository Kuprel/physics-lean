import FromAxioms.WeakAlignment
import FromAxioms.WeakPlane

/-!
# Classification on all symmetric inputs

Transport the axial identity to arbitrary momentum and timelike dyads.
Polarization extends it to all symmetric fields. In particular the
five-term form is derived from the frame law and conservation for a
quadratic symbol, with neither the Einstein operator nor gauge invariance
as an input.
-/
namespace FromAxioms.WeakField
noncomputable section
open Matrix Forces VariationalResponse

def family (a c : ℝ) (k : Vec) : Op :=
  LinearMap.toContinuousLinearMap {
    toFun := candidate a (-a) c (-c) a k
    map_add' := by
      intro h u
      funext i j
      simpa using PremiseLinks.candidate_linear a (-a) c (-c) a 1 k h u i j
    map_smul' := by
      intro r h
      funext i j
      have hz : candidate a (-a) c (-c) a k 0 i j = 0 := by
        simp [candidate, contract, tr, contract2]
      simpa [hz] using PremiseLinks.candidate_linear a (-a) c (-c) a r k 0 h i j }

theorem dyad_scale (m : ℝ) (x : Vec) : dyad (m • x) = m^2 • dyad x := by
  funext i j
  simp only [dyad, outer, Pi.smul_apply, smul_eq_mul]
  ring

theorem timelike {K : Symbol} (H : Quadratic K) (k x : Vec)
    (hx : Wigner.interval x < 0) (hp : 0 < x 0) :
    K k (dyad x) = family (longitudinal K + transverse K) (transverse K) k (dyad x) := by
  obtain ⟨L,t,s,m,hl,rfl,rfl⟩ := pair_frame k x hx hp
  let a := longitudinal K + transverse K
  let c := transverse K
  have hf : family a c (L *ᵥ plane t s) (dyad (L *ᵥ m • time)) =
      push L (family a c (plane t s) (dyad (m • time))) :=
    frame_dyad a (-a) c (-c) a hl _ _
  rw [hf, ← push_dyad, H.frames _ hl, dyad_scale, map_smul, map_smul (family a c (plane t s))]
  exact congrArg (fun y : Field => push L (m^2 • y)) (axis_eq H t s)

theorem shift (x : Vec) : ∃ m : ℝ,
    0 < m ∧ Wigner.interval (m • time + x) < 0 ∧ 0 < (m • time + x) 0 ∧
    Wigner.interval (m • time - x) < 0 ∧ 0 < (m • time - x) 0 := by
  let r := Real.sqrt (x 1^2 + x 2^2 + x 3^2)
  have hq : r ^ 2 = _ := Real.sq_sqrt (by positivity : 0 ≤ x 1^2 + x 2^2 + x 3^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  let m := |x 0| + r + 1
  have h₁ : r < m + x 0 := by unfold m; linarith [neg_le_abs (x 0)]
  have h₂ : r < m - x 0 := by unfold m; linarith [le_abs_self (x 0)]
  refine ⟨m, by unfold m; positivity, ?_, ?_, ?_, ?_⟩ <;>
    simp [Wigner.interval, time, plane, vec4_2, vec4_3] <;>
    nlinarith [pow_lt_pow_left₀ h₁ hr (by decide : (2 : ℕ) ≠ 0),
      pow_lt_pow_left₀ h₂ hr (by decide : (2 : ℕ) ≠ 0)]

theorem dyad_ext {L : Op} (ht : ∀ x, Wigner.interval x < 0 → 0 < x 0 → L (dyad x) = 0)
    (x : Vec) : L (dyad x) = 0 := by
  obtain ⟨m,hm,ha,hb,hc,hd⟩ := shift x
  have hz := ht (m • time) (by simp [Wigner.interval, time, plane, vec4_2, vec4_3]; positivity)
    (by simpa [time, plane] using hm)
  have he : dyad (m • time + x) + dyad (m • time - x) =
      (2 : ℝ) • (dyad (m • time) + dyad x) := by
    funext i j
    simp only [dyad, outer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv := congrArg L he
  rw [map_add, ht _ ha hb, ht _ hc hd, map_smul, map_add, hz, zero_add, zero_add] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_left two_ne_zero


theorem symmetric_ext {L : Op} (hd : ∀ x, L (dyad x) = 0) {h : Field} (hh : Sym h) :
    L h = 0 := by
  have he (x y : Vec) : L (outer x y + outer y x) = 0 := by
    have hxy : outer x y + outer y x = dyad (x+y) - dyad x - dyad y := by
      funext i j
      simp only [dyad, outer, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hxy, map_sub, map_sub, hd, hd, hd, sub_zero, sub_zero]
  let e := fun i : Fin 4 => (Pi.single i (1 : ℝ) : Vec)
  have hs : (∑ i, ∑ j, h i j • (outer (e i) (e j) + outer (e j) (e i))) = (2 : ℝ) • h := by
    funext l m
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, outer,
      e, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    simp [hh m l, two_mul]
  have hv := congrArg L hs
  rw [map_smul] at hv
  simp only [map_sum, map_smul, he, smul_zero, Finset.sum_const_zero] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_left two_ne_zero

/-- Two axial measurements determine the full symbol in all directions. -/
theorem classify {K : Symbol} (H : Quadratic K) (k : Vec) {h : Field} (hh : Sym h) :
    let a := longitudinal K + transverse K
    let c := transverse K
    K k h = candidate a (-a) c (-c) a k h := by
  dsimp only
  apply sub_eq_zero.mp
  let D := K k - family (longitudinal K + transverse K) (transverse K) k
  change D h = 0
  exact symmetric_ext (dyad_ext (L := D) fun x hx hp =>
    sub_eq_zero.mpr (timelike H k x hx hp)) hh

end
end FromAxioms.WeakField
