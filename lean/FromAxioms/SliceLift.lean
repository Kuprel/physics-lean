import FromAxioms.SliceSources

/-!
# Sharp sources in the scalar Hamiltonian representation

Approximation by ordinary packets puts the sharp vectors in the range
of the existing isometry. We get the heat action and a simultaneous
formula for every contractive slab insertion by taking norm limits.
-/
namespace FromAxioms.SliceLift
open Filter Topology SlabSpace SlabContraction SliceSources
open BulkState (state)
open BulkSymmetry (Motion)
open BulkPackets (clock)
open FieldProducts (Packet obs)
open ComplexOrbit (pack vac R J)
open ScalarHamiltonian (K flow)
open ScalarTransfer (Model)
open PacketLift (project encode)
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t s : ℝ} {ht : Weak t} (C : Realization ht) (A : Model ht)

def ket (x : Source ht) : K A :=
  project (realization ht) A (encode (realization ht) (data ht x))

theorem sequence (x : Source ht) :
    ∃ v : ℕ → Packet, Tendsto (fun n => state ht ((obs ht (v n)-x.val)^2)) atTop (𝓝 0) := by
  choose v h using fun n => x.approx 1 (QuarticLattice.spacing n) (MassiveGreen.spacing_pos n)
  simp only [mul_one] at h
  exact ⟨v, squeeze_zero (fun _ => BulkState.positive ht _) (fun n => (h n).le) GreenWaves.mesh⟩

variable (B : SlabContraction.Map ht)

def push (x : domain ht) : domain ht := ⟨B.op x.val, B.safe _ x.property⟩

theorem estimate (x y : domain ht) :
    ‖encode C (push B x) - encode C (push B y)‖^2 ≤ state ht ((x.val-y.val)^2) := by
  rw [ComplexOrbit.sqnorm]
  change ‖(0:ℂ)-0‖^2 + (‖onLocal C B x - onLocal C B y‖^2 + ‖(0:C.H)-0‖^2) ≤ _
  rw [sub_zero,sub_zero,norm_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    add_zero,← map_sub,← real_inner_self_eq_norm_sq]
  unfold onLocal
  rw [LinearMap.comp_apply,C.gram]
  exact (B.bounded _ (x-y).property).trans (BulkPackets.reflected_le _)

theorem convergence {v : ℕ → Packet} {x : Source ht}
    (h : Tendsto (fun n => state ht ((obs ht (v n)-x.val)^2)) atTop (𝓝 0)) (hs : 0 ≤ s) :
    Tendsto (fun n => encode C (push B (translated (v n) s))) atTop
      (𝓝 (encode C (push B (data ht (delay ht x hs))))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have p := h.sqrt
  rw [Real.sqrt_zero] at p
  apply squeeze_zero (fun _ => norm_nonneg _) _ p
  intro n
  apply Real.le_sqrt_of_sq_le
  refine (estimate C B _ _).trans_eq ?_
  change state ht ((Motion.act ht (ForwardShift.tick (clock s)) (obs ht (v n)) -
    Motion.act ht (ForwardShift.tick (clock s)) x.val)^2) = _
  rw [← map_sub,← Motion.pow, Motion.state_eq]

theorem initial (x : Source ht) : data ht (delay ht x le_rfl) = data ht x := by
  apply Subtype.ext
  change ForwardShift.T ht (clock 0) x.val = _
  rw [show clock 0 = 0 by ext; simp [clock,ForwardShift.rounded],ForwardShift.zero]
  rfl

theorem ket_limit {v : ℕ → Packet} {x : Source ht}
    (h : Tendsto (fun n => state ht ((obs ht (v n)-x.val)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => FieldProducts.ket A (v n)) atTop (𝓝 (ket A x)) := by
  let D := realization ht
  have c := convergence D (skip ht) h le_rfl
  rw [initial] at c
  have a := (project D A).continuous.continuousAt.tendsto.comp c
  exact a.congr fun n => PacketLift.project_packet D A (v n)

theorem lifted (x : Source ht) (hs : 0 ≤ s) :
    lift C A B ((flow A).T s (ket A x)) =
      encode C (push B (data ht (delay ht x hs))) := by
  obtain ⟨v,h⟩ := sequence x
  have a := ((lift C A B).continuous.comp ((flow A).T s).continuous).continuousAt.tendsto.comp
    (ket_limit A h)
  apply tendsto_nhds_unique a
  apply (convergence C B h hs).congr
  intro n
  exact (SlabSpace.lifted C A B _ hs).symm

theorem lift_source (x : Source ht) :
    lift C A B (ket A x) = encode C (push B (data ht x)) := by
  have a := lifted C A B x le_rfl
  rwa [(flow A).zero,initial] at a

theorem advance (x : Source ht) (hs : 0 ≤ s) :
    (flow A).T s (ket A x) = ket A (delay ht x hs) := by
  let D := realization ht
  exact (PacketLift.recover D A _).symm.trans
    (congrArg (project D A) (lifted D A (skip ht) x hs))

theorem matrix (x y : Source ht) :
    ⟪ket A x, ket A y⟫_ℂ = (PositiveTime.pairing ht x.val y.val : ℂ) := by
  let D := realization ht
  change ⟪ket A x, ContinuousLinearMap.adjoint (lift D A (skip ht))
    (encode D (data ht y))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,lift_source]
  change ComplexOrbit.form (pack 0 (D.j (data ht x)) 0) (pack 0 (D.j (data ht y)) 0) = _
  simp only [ComplexOrbit.form,pack,vac,R,J,map_zero,zero_mul,zero_add,inner_zero_left,
    inner_zero_right,add_zero,sub_zero,Complex.ofReal_zero,D.gram]
  rfl

theorem vacuum : ket A (unit ht) = ScalarHamiltonian.vacuum A := by
  let D := realization ht
  have e : data ht (unit ht) = translated (ht := ht) empty 0 := by
    apply Subtype.ext
    rw [PacketJoin.start,empty_obs]
    rfl
  rw [ket,e,PacketLift.project_packet,FieldProducts.ket,empty_obs,BulkState.normalized,
    Complex.ofReal_one]
  have a : FieldProducts.raw ht empty = 0 := by
    apply Subtype.ext
    change PositiveTime.center ht (obs ht empty) = (0 : BulkState.algebra ht)
    rw [empty_obs,PositiveTime.center,BulkState.normalized,one_smul,sub_self]
  have b : FieldProducts.vector A empty = 0 := by
    apply Subtype.ext
    change A.j (FieldProducts.raw ht empty) = 0
    rw [a,map_zero]
  rw [b]
  rfl

theorem equivalent {x y : Source ht} (h : BulkTransport.Agree ht x.val y.val) :
    ket A x = ket A y := by
  let D := realization ht
  apply congrArg (project D A)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have a : state ht ((x.val-y.val)^2) = 0 := by rw [sq,sub_mul,map_sub,h,sub_self]
  have b := (PacketLift.dist_le D (data ht x) (data ht y)).trans_eq a
  exact sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _))

end
end FromAxioms.SliceLift
