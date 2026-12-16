import FromAxioms.ScalarTransfer

/-!
# Removing the time mesh in the scalar transfer operators

When two half-clocks approach the same positive physical time, their
squares give identical operators. Indeed the squared norms of translated
vectors are bounded and midpoint convex along clocks. A nonzero difference
at an infinitesimal separation could be amplified without leaving that
physical time. This argument allows either parity for each half-clock.
-/
namespace FromAxioms.PhysicalTime
open ScalarTransfer ForwardShift BulkState PositiveTime QuarticLattice
open Filter Topology Real
open QuarticTori (sizes)
open SmearFourth (Weak)
open scoped InnerProductSpace Fin.CommRing
noncomputable section
variable {s u : ℝ} {a b c : Step}

def delay (v : Clock) (n : ℕ) := (v n : ℝ)*spacing n
def At (a : Step) (s : ℝ) := Tendsto (delay a.v) sizes (𝓝 s)

theorem At.add (h : At a s) (k : At b u) : At (a.add b) (s+u) := by
  unfold At at *
  exact (h.add k).congr' (Eventually.of_forall fun n => by
    simp [Step.add,delay,add_mul])

theorem accurate (hs : 0 < s) : At (half s hs) (s/2) := by
  have upper : Tendsto (fun n => s/2+spacing n) sizes (𝓝 (s/2)) := by
    simpa using (QuarticTori.joint.1.const_add (s/2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := s/2)) upper (fun n => ?_) (fun n => ?_)
  · change s/2 ≤ (rounded (s/2) n:ℝ)*spacing n
    rw [spacing,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  change (rounded (s/2) n:ℝ)*spacing n ≤ s/2+spacing n
  rw [rounded,spacing,← div_eq_mul_inv,div_le_iff₀ (by positivity),add_mul,
    inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Extend the segment from b to a once more, staying at the same physical time. -/
theorem prolong (hs : 0 < s) (h : At a s) (k : At b s) :
    ∃ c : Step, At c s ∧ b.v+c.v =ᶠ[sizes] a.v+a.v := by
  let v := a.v+a.v-b.v
  have q : Tendsto (fun n => delay a.v n + delay a.v n - delay b.v n) sizes (𝓝 s) := by
    simpa only [add_sub_cancel_right] using
      (((show Tendsto _ _ _ from h).add h).sub k)
  have p := q.eventually_const_le hs
  have w : ∀ᶠ n in sizes, b.v n ≤ a.v n+a.v n := by
    filter_upwards [p] with n hn
    simp only [delay,← add_mul,sub_nonneg] at hn
    exact_mod_cast le_of_mul_le_mul_right hn (MassiveGreen.spacing_pos n)
  have t : Tendsto (delay v) sizes (𝓝 s) := by
    apply q.congr'
    filter_upwards [w] with n hn
    simp only [delay,v,Pi.sub_apply,Pi.add_apply,Nat.cast_sub hn,Nat.cast_add,sub_mul,add_mul]
  have z : Size (s/2) v := by
    obtain ⟨C,hC⟩ := a.size.plus a.size
    refine ⟨C,?_⟩
    filter_upwards [hC,t.eventually_const_le (half_lt_self hs)] with n hn tn
    exact ⟨(Nat.sub_le _ _).trans hn.1,tn⟩
  refine ⟨⟨s/2,v,half_pos hs,z⟩,t,?_⟩
  filter_upwards [w] with n hn
  exact Nat.add_sub_of_le hn

variable {t : ℝ} {ht : Weak t} (A : Model ht)

theorem clocks (e : a.v =ᶠ[sizes] b.v) : A.U a = A.U b := by
  ext x
  refine A.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  apply ext_inner_left ℝ
  intro y
  refine A.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [A.action,A.action,A.gram,A.gram]
  change pairing ht v.val (T ht a.v u.val) = pairing ht v.val (T ht b.v u.val)
  unfold pairing
  apply tendsto_nhds_unique_of_eventuallyEq (BulkState.tendsto ht _) (BulkState.tendsto ht _)
  filter_upwards [e.filter_mono (SchwingerLimit.refines _)] with n hn
  apply congrArg (SmearFourth.E (n := n) t)
  funext z
  change v.val.val n z * u.val.val n ((tick a.v).turn (BulkSymmetry.mirror.turn z)) =
    v.val.val n z * u.val.val n ((tick b.v).turn (BulkSymmetry.mirror.turn z))
  have g : (tick a.v).p n = (tick b.v).p n := by
    change Equiv.addRight ((a.v n : Axis n),(0 : Axis n)) =
      Equiv.addRight ((b.v n : Axis n),(0 : Axis n))
    rw [hn]
  unfold BulkSymmetry.Motion.turn
  rw [g]

theorem product (a b : Step) (x : A.H) :
    ⟪A.U a x,A.U b x⟫_ℝ = ⟪x,A.U (a.add b) x⟫_ℝ := by
  rw [A.compose]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.adjoint a)) x _

theorem convex (e : b.v+c.v =ᶠ[sizes] a.v+a.v) (x : A.H) :
    2 * ‖A.U a x‖^2 ≤ ‖A.U b x‖^2 + ‖A.U c x‖^2 := by
  have h := sq_nonneg ‖A.U b x - A.U c x‖
  rw [norm_sub_sq_real,product,clocks A (a := b.add c) (b := a.add a) e,
    ← product,real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem norm_le (a : Step) (x : A.H) : ‖A.U a x‖ ≤ ‖x‖ := by
  refine ((A.U a).le_of_opNorm_le ((A.bound a).trans
    (exp_le_one_iff.mpr (by linarith only [a.pos]))) x).trans_eq (one_mul _)


theorem unique_le (hs : 0 < s) (h : At a s) (k : At b s) (x : A.H) :
    ‖A.U a x‖^2 ≤ ‖A.U b x‖^2 := by
  by_contra! bad
  let δ := ‖A.U a x‖^2 - ‖A.U b x‖^2
  have p : 0 < δ := sub_pos.mpr bad
  have gain (n : ℕ) : ∃ y z, At y s ∧ At z s ∧
      ‖A.U z x‖^2 + δ ≤ ‖A.U y x‖^2 ∧ n*δ ≤ ‖A.U y x‖^2 := by
    induction n with
    | zero => exact ⟨a,b,h,k,by unfold δ; linarith,by simp⟩
    | succ n ih =>
      obtain ⟨y,z,hy,hz,d,l⟩ := ih
      obtain ⟨w,hw,he⟩ := prolong hs hy hz
      have r := convex A (a := y) (b := z) (c := w) he x
      refine ⟨w,y,hw,hy,by linarith only [d,r],?_⟩
      rw [Nat.cast_succ]
      linarith only [l,d,r]
  obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖^2 / δ)
  obtain ⟨y,_,_,_,_,hy⟩ := gain n
  exact ((div_lt_iff₀ p).mp hn).not_ge
    (hy.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le A y x) 2))

theorem unique (hs : 0 < s) (h : At a s) (k : At b s) :
    A.U (a.add a) = A.U (b.add b) := by
  let P := A.U (a.add a) - A.U (b.add b)
  have hp : IsSelfAdjoint P := (A.adjoint _).sub (A.adjoint _)
  have r := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp).inner_map_self_eq_zero
  suffices P.toLinearMap = 0 by
    apply sub_eq_zero.mp
    exact ContinuousLinearMap.coe_injective this
  apply r.mp
  intro x
  have g := le_antisymm (unique_le A hs h k x) (unique_le A hs k h x)
  change ⟪A.U (a.add a) x - A.U (b.add b) x,x⟫_ℝ = 0
  rw [real_inner_comm,inner_sub_right,← product,← product,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,g,sub_self]

theorem add (hs : 0 < s) (hu : 0 < u) (x : A.H) :
    transfer ht A (s+u) (add_pos hs hu) x =
      transfer ht A s hs (transfer ht A u hu x) := by
  let a := half s hs
  let b := half u hu
  have k : At (a.add b) ((s+u)/2) := by
    rw [add_div]
    exact (accurate hs).add (accurate hu)
  unfold transfer
  rw [unique A (half_pos (add_pos hs hu)) (accurate _) k,← A.compose]
  apply congrArg (fun p : A.H →L[ℝ] A.H => p x)
  apply clocks
  change (a.v+b.v)+(a.v+b.v) =ᶠ[sizes] (a.v+a.v)+(b.v+b.v)
  rw [add_add_add_comm]


end
end FromAxioms.PhysicalTime
