import checks.CheckGapPacket

/-!
# A charge implementing time translations on a whole local algebra
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay TraceHeat WilsonTime Metric
open scoped ContDiff
variable {d R s : ℝ} {n : ℕ}

theorem smearing (p : 0 < d) (u : |s| ≤ R) (b : R+6*d+4 ≤ n) :
    Smearing d (pulse s) (cutoff n n) (packet s n n) := by
  refine ⟨(isCompact_closedBall s 1).of_isClosed_subset (isClosed_tsupport _) (pulse_time s),
    fun t => by rw [pulse_apply,Complex.ofReal_re],pulse_integral _,box_compact _ _,
    packet_apply _ _ _,closedBall 0 (3*d),isCompact_closedBall _ _,region_ball p,
    0,n-1,by linarith [abs_nonneg s],?_,?_⟩
  · intro x hx
    rw [mem_ball,dist_zero_right] at hx
    exact box_one hx.le
  intro x hx e z hz
  rw [mem_closedBall,dist_zero_right] at hz
  rw [mem_ball,dist_zero_right,not_lt] at e
  have y := pulse_time s hx
  rw [mem_closedBall,Real.dist_eq] at y
  have t : |time (x-z)| ≤ R+1+3*d := by
    change |time x-time z| ≤ _
    linarith only [abs_sub (time x) (time z),abs_add_le (time x-s) s,
      show |time x-s+s| = |time x| by rw [sub_add_cancel],
      y,u,hz,(coord_bounds z).2]
  have l : (n:ℝ)-1 ≤ ‖spatial (x-z)‖ + 3*d := by
    change _ ≤ ‖spatial x-spatial z‖ + _
    linarith only [e,norm_le_norm_sub_add (spatial x) (spatial z),hz,(coord_bounds z).1]
  change time (x-z)^2 - ‖spatial (x-z)‖^2 < 0
  apply sub_neg.mpr
  exact sq_lt_sq.mpr ((show |time (x-z)| < ‖spatial (x-z)‖ by linarith).trans_le
    (le_abs_self _))

def field (T : Hierarchy C) (s : ℝ) (n : ℕ) : Op T :=
  T.theory.fields.field (density T) (packet s n n)

def charge (T : Hierarchy C) (s : ℝ) (n : ℕ) : Op T :=
  field T s n - ⟪T.theory.fields.vacuum.val,create T (field T s n)⟫_ℂ • (1 : Op T)

theorem charge_state (T : Hierarchy C) (s : ℝ) (n : ℕ) :
    create T (charge T s n) = centered T (create T (field T s n)) := rfl

theorem charge_local (T : Hierarchy C) (n : ℕ) (u : |s| ≤ R) :
    LocalOp T ((n:ℝ)+R+3) (charge T s n) := by
  rw [charge,sub_eq_add_neg,← neg_one_smul ℂ]
  exact .add (.field _ _ (support n u)) (.smul _ (.smul _ .one))

theorem charge_acts (h : T.Reconstructed) (P : Phases T) (p : 0 < d)
    (u : |s| ≤ R) (b : R+6*d+4 ≤ n) : implements T d (charge T s n) := by
  intro a m hm
  rw [charge,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_sub_sub_cancel_right]
  exact generator h P (smearing p u b) a m hm

theorem packet_real (s : ℝ) (n : ℕ) : conjugateTest (packet s n n) = packet s n n := by
  apply SchwartzMap.ext
  intro x
  change starRingEnd ℂ (packet s n n x) = _
  rw [packet_apply,pulse_apply,map_mul,Complex.conj_ofReal]
  change starRingEnd ℂ (box n n _) * _ = box n n _ * _
  rw [box,Complex.conj_ofReal]

theorem charge_paired (h : T.Reconstructed) (P : Phases T) (s : ℝ) (n : ℕ) :
    Paired T (charge T s n) (charge T s n) := by
  have j : Paired T (field T s n) (field T s n) := by
    intro v w
    have k := (P.source T.selected).stressAdjoint timeAxis timeAxis
    rw [(P.source T.selected).commonAdjoint] at k
    unfold field density
    rw [h.axioms.w1.adjoint,k,packet_real]
  have e : starRingEnd ℂ ⟪T.theory.fields.vacuum.val,create T (field T s n)⟫_ℂ =
      ⟪T.theory.fields.vacuum.val,create T (field T s n)⟫_ℂ := by
    rw [inner_conj_symm]
    exact j _ _
  intro v w
  simp only [charge,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    Submodule.coe_sub,Submodule.coe_smul,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,e,j v w]

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.smearing
#print axioms WilsonPublicCheck.Charge.field
#print axioms WilsonPublicCheck.Charge.charge
#print axioms WilsonPublicCheck.Charge.charge_state
#print axioms WilsonPublicCheck.Charge.charge_local
#print axioms WilsonPublicCheck.Charge.charge_acts
#print axioms WilsonPublicCheck.Charge.packet_real
#print axioms WilsonPublicCheck.Charge.charge_paired
