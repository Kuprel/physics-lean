import math.BTZBarrier
import math.BTZTime

/-!
# The outer root is the causal escape threshold
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

open Filter
variable {L G M J p q r : ℝ}

theorem Radii.optical_growth (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G)
    (hr : p < r) {y : ℝ} (hy : r ≤ y) :
    BTZ.lapse L G M J r / r^2 ≤ BTZ.lapse L G M J y / y^2 := by
  have hp := (abs_nonneg q).trans h.order
  have h0 := hp.trans_lt hr
  have h1 := h0.trans_le hy
  have e (x : ℝ) (hx : 0 < x) :
      BTZ.lapse L G M J x / x^2 = (1-p^2/x^2)*(1-q^2/x^2)/L^2 := by
    rw [h.factor hL hG hx]
    field_simp
  have mono (b : ℝ) : 1-b^2/r^2 ≤ 1-b^2/y^2 :=
    sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg b) (by positivity)
      (pow_le_pow_left₀ h0.le hy 2)) _
  rw [e r h0,e y h1]
  apply div_le_div_of_nonneg_right _ (sq_nonneg L)
  refine mul_le_mul (mono _) (mono _) ?_ ?_
  · rw [sub_nonneg,div_le_one (by positivity),←sq_abs q]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.order.trans hr.le) _
  · rw [sub_nonneg,div_le_one (by positivity)]
    exact pow_le_pow_left₀ hp (hr.le.trans hy) _

/-- The reciprocal radius decreases linearly to zero while the angle
corotates. Both time and angle have finite limits at the boundary. -/
theorem Radii.escapes (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hr : p < r) :
    Escapes L G M J r := by
  have hp := ((abs_nonneg q).trans h.order).trans_lt hr
  let c := BTZ.lapse L G M J r / r^2 / 2
  have hc : 0 < c := by have := h.lapse_pos hL hG hr; unfold c; positivity
  let T := r⁻¹ / c
  have hT : 0 < T := by unfold T; positivity
  let z := fun s => r⁻¹ - c*s
  let x := fun s => -(4*G*J)/(3*c)*z s^3
  have pos (s) (hs : s < T) : 0 < z s := by
    rw [show z s = r⁻¹ - s*c by unfold z; ring, sub_pos]
    exact (lt_div_iff₀ hc).mp hs
  have cont : Continuous z := by unfold z; fun_prop
  have dc (s) : HasDerivAt z (-c) s := by
    simpa [z] using ((hasDerivAt_id' s).const_mul c).const_sub r⁻¹
  refine ⟨T,id,fun s => (z s)⁻¹,x,fun _ => 1,fun s => c/(z s)^2,
    fun s => 4*G*J*(z s)^2,T,x T,hT,by simp [z],fun s hs => inv_pos.mpr (pos s hs.2),
    continuousOn_const,?_,tendsto_id.mono_left nhdsWithin_le_nhds,?_,?_⟩
  · intro s hs
    have hz := pos s hs.2
    have hy : r ≤ (z s)⁻¹ := by
      rw [← inv_inv r,inv_le_inv₀ (inv_pos.mpr hp) hz]
      exact sub_le_self _ (mul_nonneg hc.le hs.1)
    refine ⟨hasDerivAt_id _,by simpa using! (dc s).inv hz.ne',?_,zero_le_one,
      fun h => (one_ne_zero h).elim,?_⟩
    · refine (((dc s).pow 3).const_mul (-(4*G*J)/(3*c))).congr_deriv ?_
      norm_num
      field_simp
    rw [cone _ _ _ _ _ _ _ (inv_pos.mpr hz)]
    have cap := h.optical_growth hL hG hr hy
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at cap
    simp only [mul_one,one_pow,inv_pow,div_inv_eq_mul,sub_self,
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_nonpos]
    unfold c
    field_simp at cap ⊢
    linarith
  · exact (show Continuous x by unfold x; fun_prop).continuousWithinAt
  · refine tendsto_inv_nhdsGT_zero.comp (show Tendsto z (𝓝[<] T) (𝓝[>] 0) from ?_)
    rw [tendsto_nhdsWithin_iff]
    have he : z T = 0 := by unfold T z; field_simp; ring
    refine ⟨he ▸ cont.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pos s hs

theorem Radii.escape_iff (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) :
    Escapes L G M J r ↔ p < r :=
  ⟨fun e => lt_of_not_ge fun hr => h.no_escape hL hG hr e, h.escapes hL hG⟩

/-- The quotient from the two chiral rates has the BTZ metric, exactly
the angular fibers, a regular escaping exterior, and the signed horizon
data. The final implication excludes only the zero-radius limit. -/
theorem rotating (hL : 0 < L) (hG : 0 < G) (h : |J| ≤ M*L) :
    let a := left L G M J
    let b := right L G M J
    let k := √a
    let l := √b
    let P := plus L G M J
    let Q := minus L G M J
    0 ≤ a ∧ 0 ≤ b ∧
    (∃ πq : region k l → exterior k l, IsCoveringMap πq ∧ Function.Surjective πq ∧
      ∀ X Y, πq X = πq Y ↔ ∃ j : ℤ, X.val = orbit (hill a) (hill b) Y.val (j*(2*π))) ∧
    (∀ t y x u w v : ℝ, -L^2 * (velocity a b (t/L) (y/L) x (u/L) (y*w/L) v).det =
      BTZ.normSq L G M J y ![u,w,v]) ∧
    Radii L G M J P Q ∧
    (∀ y : ℝ, Escapes L G M J y ↔ P < y) ∧
    (∀ y : ℝ, P < y → 0 < BTZ.lapse L G M J y ∧ (tensor L G M J y).det ≠ 0) ∧
    (0 < P → (tensor L G M J P).det ≠ 0 ∧
      tensor L G M J P *ᵥ generator L P Q = ![0,P,0] ∧
      (∀ v, BTZ.normSq L G M J P ![1,0,v] = 0 ↔ v = Q/(L*P))) := by
  intro a b k l P Q
  obtain ⟨ha,hb⟩ := (real_rates hL hG).mp h
  have hk : 0 ≤ k := sqrt_nonneg _
  have hl : 0 ≤ l := sqrt_nonneg _
  have H : Radii L G M J P Q := signed hL hG h
  refine ⟨ha,hb,⟨collapse hk hl,(regular hk hl).1,(regular hk hl).2.1,?_⟩,
    pullback hL G M J,H,fun _ => H.escape_iff hL hG,?_,?_⟩
  · intro X Y
    have e := quotient_orbits hk hl X Y
    have ka : k^2 = a := sq_sqrt ha
    have lb : l^2 = b := sq_sqrt hb
    rw [ka,lb] at e
    exact e
  · intro y hy
    exact ⟨H.lapse_pos hL hG hy,(nonsingular L G M J
      (((abs_nonneg Q).trans H.order).trans_lt hy)).1⟩
  · intro hp
    exact ⟨(nonsingular L G M J hp).1,H.normal hL hG hp,H.velocity hL hG hp⟩

end
end Theory.BTZQuotient
