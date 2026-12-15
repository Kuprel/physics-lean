import FromAxioms.GravityActionLinks

/-!
# Ordering events on two clocks in a stationary spherical vacuum

Two hovering clocks start at advanced time zero. At the same positive
elapsed proper time the event on the outer clock can signal the event on
the inner clock. The reverse is impossible. Exchanging the positions of
the two laboratories therefore exchanges their order. These are classical
branches. Coherent control of the branches is an additional hypothesis.
-/
namespace FromAxioms.ClockOrder
open Curvature Schwarzschild SphericalVacuum GravityActionLinks PalatiniVariation Set
noncomputable section

abbrev Event := Fin 4 → ℝ

def Before (m : ℝ) (x y : Event) : Prop :=
  ∃ γ v : ℝ → Event, γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivAt γ (v t) t ∧ 0 < γ t 1 ∧
    FutureCausal m (γ t 1) (Real.sin (γ t 2)) (v t)

theorem necessary {m : ℝ} {x y : Event} (h : Before m x y) : x 0 ≤ y 0 := by
  obtain ⟨γ,v,rfl,rfl,hγ⟩ := h
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => γ t 0) (v t 0) t :=
    fun t ht => hasDerivAt_pi.mp (hγ t ht).1 0
  have hm : MonotoneOn (fun t => γ t 0) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      exact advanced_time (hγ t ht').2.2
  exact hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

def atRadius (v r : ℝ) : Event := ![v,r,Real.pi/2,0]

theorem inward {m r s v w : ℝ} (hm : 0 < m) (hr : 2*m < r) (hs : r < s)
    (hw : v < w) : Before m (atRadius v s) (atRadius w r) := by
  let γ := fun t : ℝ => atRadius (v + (w-v)*t) (s + (r-s)*t)
  let X : Event := ![w-v,r-s,0,0]
  refine ⟨γ,fun _ => X,by simp [γ],by simp [γ],?_⟩
  intro t ht
  have hb : 2*m < γ t 1 := by
    change 2*m < s + (r-s)*t
    nlinarith [ht.2]
  have hp : 0 < γ t 1 := by linarith
  have hf : 0 < lapse m (γ t 1)⁻¹ := by
    simpa using lapse_pos (G := 1) (M := m) hp (by simpa using hb)
  refine ⟨?_,hp,?_⟩
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [γ,atRadius,X]
    · simpa using (hasDerivAt_id' t).const_mul (w-v)
    · simpa using (hasDerivAt_id' t).const_mul (r-s)
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  · have hv := sub_pos.mpr hw
    have hz := sub_neg.mpr hs
    constructor <;> rw [form_eq] <;> simp [X,future,outgoingRay,ingoingRay]
    · linarith [mul_neg_of_pos_of_neg hv hz,mul_pos (mul_pos hf hv) hv]
    · linarith [mul_pos hf hv]

def clock (m τ r : ℝ) := atRadius (τ / Real.sqrt (lapse m r⁻¹)) r

theorem rate {m r : ℝ} (hp : 0 < lapse m r⁻¹) (s : ℝ) :
    form m r s ![1,0,0,0] ![1,0,0,0] = -(Real.sqrt (lapse m r⁻¹))^2 := by
  rw [form_eq,Real.sq_sqrt hp.le]
  simp

theorem ordered {m r s τ : ℝ} (hm : 0 < m) (hr : 2*m < r) (hs : r < s) (hτ : 0 < τ) :
    Before m (clock m τ s) (clock m τ r) ∧ ¬ Before m (clock m τ r) (clock m τ s) := by
  have rp : 0 < r := by linarith
  have hp : 0 < lapse m r⁻¹ := by
    simpa using lapse_pos (G := 1) (M := m) rp (by simpa using hr)
  have he : lapse m r⁻¹ < lapse m s⁻¹ :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left (inv_strictAnti₀ rp hs)
      (show 0 < 2*m by positivity)) _
  have hv := div_lt_div_of_pos_left hτ (Real.sqrt_pos.mpr hp) (Real.sqrt_lt_sqrt hp.le he)
  exact ⟨inward hm hr hs hv,fun h => hv.not_ge (necessary h)⟩

open AntiDeSitter

def reading (F : SmoothFn 4) (τ : ℝ) (x : Event) :=
  atRadius (τ / Real.sqrt (F.val x)) (R.val x)

theorem solution (m : ℝ) :
    let F := lapse (constFn m) U
    Stationary frame (leviCivita frame (metricF F R sine) (inverseF F U coshFn))
      (metricF F R sine) (inverseF F U coshFn) vol 0 1 0 := by
  let Q := constFn m * U^2
  have hd : ∀ i, frame i (lapse (constFn m) U) = if i = 1 then 2*Q else 0 := by
    intro i
    simpa only [Q,U,mul_assoc] using (ingoing_smooth_chart m).lapse_deriv i
  exact (spherical_iff _ _ hd).mpr ((vacuum_iff _ _ hd).mpr ⟨m,rfl⟩)

/-- A zero of the lapse at radius 2m fixes the mass. The ordering
uses the resulting lapse at the clocks, without prescribing their rates. -/
theorem from_action (F Q : SmoothFn 4)
    (radial : ∀ i, frame i F = if i = 1 then 2*Q else 0)
    (action : Stationary frame (leviCivita frame (metricF F R sine) (inverseF F U coshFn))
      (metricF F R sine) (inverseF F U coshFn) vol 0 1 0)
    {m τ : ℝ} {z x y : Event} (hz : F.val z = 0) (hm : R.val z = 2*m)
    (hr : 2*m < R.val x) (hs : R.val x < R.val y) (hτ : 0 < τ) :
    Before m (reading F τ y) (reading F τ x) ∧
      ¬Before m (reading F τ x) (reading F τ y) := by
  obtain ⟨M,hM⟩ := (vacuum_iff F Q radial).mp ((spherical_iff F Q radial).mp action)
  have h (p : Event) : F.val p = lapse M (R.val p)⁻¹ := by
    rw [hM,lapse,show (2 : SmoothFn 4) = constFn 2 from (map_ofNat _ 2).symm]
    simp [lapse,R,U,expCoord,constFn,Real.exp_neg]
  have hp : 0 < R.val z := Real.exp_pos _
  have h0 := (lapse_eq_zero_iff 1 M (R.val z) hp.ne').mp (by simpa [← h] using hz)
  have em : M = m := by linarith
  subst M
  rw [reading,reading,h,h]
  exact ordered (by linarith) hr hs hτ

end
end FromAxioms.ClockOrder
