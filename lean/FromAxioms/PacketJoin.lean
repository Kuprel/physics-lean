import FromAxioms.PacketLift

/-!
# Joining positive-time packets

Time translations are applied to the actual Schwartz tests. At positive
times they agree in all bulk moments with the rounded lattice shifts.
The moment bounds below are independent of the intervening gaps.
-/
namespace FromAxioms.PacketJoin
open BulkState (algebra state)
open BulkSymmetry BulkDistribution ForwardShift
open BulkTransport (Agree)
open FieldProducts (Packet obs ket)
open ThreePackets (shift)
open BulkPackets (Slab clock)
open SmearFourth (Weak)
open ScalarTransfer (Model)
open SlabSpace (translated)
noncomputable section

def delay (v : Packet) (s : ℝ) : Packet where
  length := v.length
  f i := shift (max 0 s) (v.f i)
  slab i := by
    obtain ⟨D,b⟩ := v.slab i
    let t := max 0 s
    refine ⟨⌈D+t⌉₊,fun z a => ?_⟩
    have q := b (z-(t,0)) a
    change 0 ≤ z.1-t ∧ z.1-t ≤ D at q
    exact ⟨by linarith only [q.1,show 0 ≤ t from le_max_left _ _],
      le_trans (by linarith only [q.2] : z.1 ≤ D+t) (Nat.le_ceil _)⟩

def append (m v : Packet) : Packet where
  length := m.length+v.length
  f := Fin.append m.f v.f
  slab i := by
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact m.slab j
    | right j => rw [Fin.append_right]; exact v.slab j

def join (m v : Packet) (d : ℝ) := append m (delay v d)

variable {t : ℝ} (ht : Weak t)

theorem multiply (m v : Packet) : obs ht (append m v) = obs ht m * obs ht v := by
  have e := Fin.prod_univ_add (a := m.length) (b := v.length)
    (fun i => Φ ht (Fin.append m.f v.f i))
  simp only [Fin.append_left,Fin.append_right] at e
  exact e

theorem start (v : Packet) : (translated (ht := ht) v 0).val = obs ht v := by
  change T ht (clock 0) _ = _
  rw [show clock 0 = 0 by ext; simp [clock,rounded],ForwardShift.zero]

theorem transport (v : Packet) {s : ℝ} (p : 0 ≤ s) :
    Agree ht (translated v s).val (obs ht (delay v s)) := by
  rcases p.eq_or_lt with e|q
  · rw [← e,start]
    have k (x : Test) : shift 0 x = x := by ext z; exact congrArg x (sub_zero z)
    simp only [obs,delay,max_self,k]
    exact fun _ => rfl
  simp only [obs,delay,max_eq_right q.le]
  exact FieldProducts.shift_obs ht v q

theorem combine (m v : Packet) {d : ℝ} (p : 0 ≤ d) :
    Agree ht (obs ht m * (translated v d).val) (obs ht (join m v d)) := by
  intro G
  rw [join,multiply,mul_comm (obs ht m),mul_assoc,transport ht v p]
  rw [← mul_assoc,mul_comm (obs ht (delay v d))]

theorem power {a b : algebra ht} (h : Agree ht a b) (k : ℕ) :
    Agree ht (a^k) (b^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact fun _ => rfl
  | succ k ih =>
    intro G
    rw [pow_succ,pow_succ,mul_assoc,ih,← mul_assoc,mul_comm _ a,mul_assoc,h,
      ← mul_assoc,mul_comm b]

theorem moment (v : Packet) (s : ℝ) (k : ℕ) :
    state ht ((obs ht (delay v s)^k)^2) = state ht ((obs ht v^k)^2) := by
  have q := power ht (power ht (transport ht v (show 0 ≤ max 0 s from le_max_left _ _)) k) 2 1
  rw [mul_one,mul_one] at q
  have j : obs ht (delay v (max 0 s)) = obs ht (delay v s) := by
    simp only [obs,delay,max_eq_right (le_max_left (0:ℝ) s)]
    rfl
  rw [j] at q
  rw [← q]
  change state ht ((Motion.act ht (tick (clock (max 0 s))) (obs ht v) ^ k)^2) = _
  rw [← Motion.pow,← Motion.pow,Motion.state_eq]

theorem product (m v : Packet) (d : ℝ) (k : ℕ) :
    state ht ((obs ht (join m v d)^k)^2) ≤
      state ht ((obs ht m^(k*2))^2) + state ht ((obs ht v^(k*2))^2) := by
  rw [join,multiply,← moment ht v d (k*2),pow_mul,pow_mul,mul_pow,mul_pow]
  let a := (obs ht m^k)^2
  let b := (obs ht (delay v d)^k)^2
  have p := BulkState.positive ht (a-b)
  rw [sub_sq,two_mul,add_mul,map_add,map_sub,map_add] at p
  change state ht (a*b) ≤ state ht (a^2) + state ht (b^2)
  linarith only [p,BulkState.positive ht a,BulkState.positive ht b]

variable {ht} (A : Model ht)

theorem time (v : Packet) {s : ℝ} (p : 0 ≤ s) :
    (ScalarHamiltonian.flow A).T s (ket A v) = ket A (delay v s) := by
  let C := SlabSpace.realization ht
  have k : PacketLift.encode C (translated v s) = PacketLift.encode C (translated (delay v s) 0) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_sq_le_sq _ le_rfl
    apply (PacketLift.dist_le C _ _).trans
    rw [start,SlabCutoff.null ht (transport ht v p),zero_pow (by decide : 2 ≠ 0)]
  have h := SlabSpace.lifted C A (SlabContraction.skip ht) v p
  rw [← PacketLift.recover C A ((ScalarHamiltonian.flow A).T s (ket A v)),h]
  exact (congrArg (PacketLift.project C A) k).trans (PacketLift.project_packet C A _)

end
end FromAxioms.PacketJoin
