import FromAxioms.SliceMotion
import FromAxioms.SliceApprox
import FromAxioms.PacketInsertion

/-!
# Sharp sources in the positive-time space

We close the ordinary positive-time packets in the state seminorms
obtained by multiplying by a fixed observable. This closure is again
multiplicative and is preserved by the forward clocks.
-/
namespace FromAxioms.SliceSources
open QuarticLattice BulkSymmetry SlabContraction
open ForwardShift (Clock T tick)
open BulkPackets (clock Slab)
open BulkState (algebra state)
open BulkDistribution (Test Φ)
open BulkTransport (Agree)
open FieldProducts (Packet obs)
open SmearFourth (Weak)
open scoped Fin.CommRing
noncomputable section
variable {t s : ℝ} (ht : Weak t)

def Approx (x : algebra ht) := ∀ (a : algebra ht) (ε : ℝ), 0 < ε →
  ∃ u : Packet, state ht (((obs ht u - x)*a)^2) < ε

structure Source where
  val : algebra ht
  support : Local ht val
  approx : Approx ht val

def empty : Packet := ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩

def singleton {f : Test} (h : Slab f) : Packet := ⟨1,fun _ => f,fun _ => h⟩

theorem empty_obs : obs ht empty = 1 := by
  change (∏ i : Fin 0, Φ ht (Fin.elim0 i)) = 1
  simp
theorem single_obs {f : Test} (h : Slab f) : obs ht (singleton h) = Φ ht f := by
  change (∏ _ : Fin 1, Φ ht f) = Φ ht f
  simp

theorem packet (v : Packet) : Approx ht (obs ht v) := by
  intro a ε p
  exact ⟨v, by simpa using p⟩

theorem product {x y : algebra ht} (u : Approx ht x) (v : Approx ht y) :
    Approx ht (x*y) := by
  intro a ε p
  obtain ⟨m,hm⟩ := u (y*a) (ε/4) (by positivity)
  obtain ⟨n,hn⟩ := v (obs ht m*a) (ε/4) (by positivity)
  refine ⟨PacketJoin.append m n,?_⟩
  let X := (obs ht m - x)*(y*a)
  let Y := (obs ht n - y)*(obs ht m*a)
  have e : (obs ht (PacketJoin.append m n) - x*y)*a = X+Y := by
    rw [PacketJoin.multiply]
    unfold X Y
    ring
  have d : (X+Y)^2 = (X^2+X^2)+(Y^2+Y^2)-(X-Y)^2 := by ring
  rw [e,d,map_sub,map_add,map_add,map_add]
  change state ht (X^2) < _ at hm
  change state ht (Y^2) < _ at hn
  linarith only [hm, hn, BulkState.positive ht (X-Y)]

theorem inverse (v : Clock) (a : algebra ht) : ∃ b : algebra ht, T ht v b = a := by
  let p := move (fun n => (-(v n : Axis n),0))
  refine ⟨Motion.act ht p a,?_⟩
  apply Subtype.ext
  funext n x
  change a.val n (p.turn ((tick v).turn x)) = _
  apply congrArg (a.val n)
  ext i
  change x (i + (-(v n : Axis n),0) + ((v n : Axis n),0)) = x i
  rw [add_assoc,show (-(v n : Axis n), (0 : Axis n)) + ((v n : Axis n),0) =
    (0 : Site n) from Prod.ext (neg_add_cancel (v n : Axis n)) (zero_add (0 : Axis n)),add_zero]

theorem weighted {x y : algebra ht} (h : Agree ht x y) (a : algebra ht) :
    Agree ht (x*a) (y*a) := by
  intro b
  rw [mul_assoc,mul_assoc,h]

theorem next {x : algebra ht} (u : Approx ht x) (hs : 0 ≤ s) :
    Approx ht (T ht (clock s) x) := by
  intro a ε p
  obtain ⟨b,rfl⟩ := inverse ht (clock s) a
  obtain ⟨m,q⟩ := u b ε p
  refine ⟨PacketJoin.delay m s,?_⟩
  have h : Agree ht (T ht (clock s) (obs ht m)) (obs ht (PacketJoin.delay m s)) :=
    PacketJoin.transport ht m hs
  rw [sub_mul,sub_sq_comm,PacketInsertion.replace (weighted ht h _),sub_sq_comm]
  unfold T
  rw [← Motion.mul,← Motion.mul,← map_sub,← Motion.pow,Motion.state_eq,← sub_mul]
  exact q

def unit : Source ht where
  val := 1
  support := SlabContraction.one ht
  approx := by rw [← empty_obs ht]; exact packet ht _

def mul (x y : Source ht) : Source ht where
  val := x.val * y.val
  support := SlabContraction.mul ht x.support y.support
  approx := product ht x.approx y.approx

def delay (x : Source ht) (hs : 0 ≤ s) : Source ht where
  val := T ht (clock s) x.val
  support := later ht x.support (SlabSpace.clock_size s)
  approx := next ht x.approx hs

def atom (f : Test) (hs : 0 ≤ s) : Source ht where
  val := SliceSections.insert ht f s
  support := SliceMotion.local_field ht hs _
  approx := by
    intro a ε p
    obtain ⟨g,h,b⟩ := SliceApprox.approximate ht f hs a p
    exact ⟨singleton h,by rw [single_obs]; exact b⟩

def data (x : Source ht) : domain ht := ⟨x.val,x.support⟩

theorem moment (x : Source ht) (hs : 0 ≤ s) (k : ℕ) :
    state ht (((delay ht x hs).val^k)^2) = state ht ((x.val^k)^2) := by
  change state ht ((Motion.act ht (tick (clock s)) x.val ^ k)^2) = _
  rw [← Motion.pow, ← Motion.pow, Motion.state_eq]

theorem moments (x y : Source ht) (k : ℕ) :
    state ht (((mul ht x y).val^k)^2) ≤
      state ht ((x.val^(k*2))^2) + state ht ((y.val^(k*2))^2) := by
  change state ht (((x.val*y.val)^k)^2) ≤ _
  rw [pow_mul,pow_mul,mul_pow,mul_pow]
  let a := (x.val^k)^2
  let b := (y.val^k)^2
  have p := BulkState.positive ht (a-b)
  rw [sub_sq,two_mul,add_mul,map_add,map_sub,map_add] at p
  change state ht (a*b) ≤ state ht (a^2) + state ht (b^2)
  linarith only [p,BulkState.positive ht a,BulkState.positive ht b]

end
end FromAxioms.SliceSources
