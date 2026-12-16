import FromAxioms.ChainLaw

/-!
# Spatial translations and parity of the real-time distributions

Spatial motions commute with the time delays used in assembling a
Euclidean packet and with reflection in time. Euclidean invariance of
the full product then gives equality of the joint real-time laws.
-/
namespace FromAxioms.ChainSpace
open BulkDistribution (Test Φ Plane)
open FieldProducts (Packet back obs)
open PacketJoin (delay append join)
open PlaneReflection (swap reflect)
open BulkState (state)
open ScalarChain (Slab assemble)
open ChainLaw (law data)
open ChainTube (moment)
open SmearFourth (Weak)
noncomputable section

variable {t : ℝ} {ht : Weak t} {ι : Type}

structure Motion (ht : Weak t) where
  act : Test →L[ℝ] Test
  support : ∀ (f : Test) (z : Plane), act f z ≠ 0 → ∃ x, f (z.1,x) ≠ 0
  reverse : ∀ f, reflect (act f) = act (reflect f)
  shift : ∀ r f, ThreePackets.shift r (act f) = act (ThreePackets.shift r f)
  invariant : ∀ (n : ℕ) (f : Fin n → Test),
    state ht (∏ i, Φ ht (act (f i))) = state ht (∏ i, Φ ht (f i))

def translation (ht : Weak t) (x : ℝ) : Motion ht where
  act := SchwartzMap.compSubConstCLM ℝ (0,x)
  support f z p := by
    change f (z.1-0,z.2-x) ≠ 0 at p
    exact ⟨z.2-x,by simpa using p⟩
  reverse f := by
    ext z
    change f (-z.1-0,z.2-x) = f (-(z.1-0),z.2-x)
    simp
  shift r f := by
    ext z
    change f (z-(r,0)-(0,x)) = f (z-(0,x)-(r,0))
    rw [sub_right_comm]
  invariant _ f := BulkTransport.invariant ht Finset.univ f (0,x)

def parity (ht : Weak t) : Motion ht where
  act := swap.comp (reflect.comp swap)
  support _ z p := ⟨-z.2,p⟩
  reverse _ := rfl
  shift r f := by
    ext z
    change f (z.1-r,-(z.2-0)) = f (z.1-r,-z.2-0)
    simp
  invariant _ f :=
    (PlaneReflection.swap_invariant ht Finset.univ (fun i => reflect (swap (f i)))).trans
      (PlaneReflection.quarter_turn ht Finset.univ f)

variable (g : Motion ht)

def packet (v : Packet) : Packet where
  length := v.length
  f i := g.act (v.f i)
  slab i := by
    obtain ⟨n,a⟩ := v.slab i
    refine ⟨n,fun z p => ?_⟩
    obtain ⟨x,q⟩ := g.support _ _ p
    exact a (z.1,x) q

def slab (a : Slab ι) : Slab ι where
  gap := a.gap
  duration := a.duration
  pos := a.pos
  fields := packet g a.fields
  fits i z p := by
    obtain ⟨x,q⟩ := g.support _ _ p
    exact a.fits i (z.1,x) q

theorem delays (v : Packet) (r : ℝ) :
    delay (packet g v) r = packet g (delay v r) := by
  unfold delay packet
  congr 1
  exact funext fun i => g.shift _ _

theorem appends (a b : Packet) :
    append (packet g a) (packet g b) = packet g (append a b) := by
  have j : Fin.append (fun i => g.act (a.f i)) (fun i => g.act (b.f i)) =
      fun i => g.act (Fin.append a.f b.f i) := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left]
    | right i => rw [Fin.append_right,Fin.append_right]
  unfold append packet
  congr 1

theorem assembled (j : ι) (v : Packet) (s : ι → ℝ) (l : List (Slab ι)) :
    assemble j (packet g v) s (l.map (slab g)) = packet g (assemble j v s l) := by
  induction l with
  | nil => exact delays g v (s j)
  | cons a l ih =>
    rw [List.map_cons,assemble,assemble,ih]
    change delay (join (packet g a.fields) (packet g _) a.duration) (s a.gap) = _
    rw [join,delays,appends,delays]
    rfl

theorem product (u v : Packet) :
    state ht (back ht (packet g u) * obs ht (packet g v)) = state ht (back ht u * obs ht v) := by
  have a := g.invariant (u.length+v.length) (Fin.append (fun i => reflect (u.f i)) v.f)
  rw [Fin.prod_univ_add,Fin.prod_univ_add (a := u.length) (b := v.length)
    (fun i => Φ ht (Fin.append (fun i => reflect (u.f i)) v.f i))] at a
  simp only [Fin.append_left,Fin.append_right] at a
  unfold back obs
  simp only [packet,g.reverse]
  exact a

theorem euclidean (j : ι) (v u : Packet) (l : List (Slab ι)) (s : ι → ℝ) :
    moment ht j (packet g v) (packet g u) (l.map (slab g)) s = moment ht j v u l s := by
  rw [moment,moment,assembled,product]

theorem invariant [Fintype ι] (j : ι) (v u : Packet) (l : List (Slab ι)) :
    law ht j (packet g v) (packet g u) (l.map (slab g)) = law ht j v u l :=
  FiniteIdentity.unique (data ht _ _ _ _) (data ht _ _ _ _) (fun s _ => euclidean g j v u l s)

end
end FromAxioms.ChainSpace
