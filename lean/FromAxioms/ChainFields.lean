import FromAxioms.ChainLaw
import FromAxioms.ParameterTube
import FromAxioms.SchwartzComplete

/-!
# Varying the spacetime tests of a scalar chain

A source in a closed positive-time slab can be varied in its full
Schwartz topology. First isolate the field inside the Euclidean moment.
Continuity and linearity then pass through all time continuations and
the joint distributional limit. This result concerns Euclidean slab
smearings and the independent real-time translations of their packets.
-/
namespace FromAxioms.ChainFields
open BulkDistribution (Test Plane Φ)
open FieldProducts (Packet obs back shifted)
open BulkState (state algebra)
open PacketJoin (append delay join)
open ScalarChain (Slab assemble)
open ChainLaw (law data)
open ChainTube (moment)
open ParameterTube (Linear)
open SmearFourth (Weak)
open Topology Set
noncomputable section

def sources (d : ℝ) : Submodule ℝ Test where
  carrier := {f | ∀ z : Plane, z.1 ∉ Icc (0:ℝ) d → f z = 0}
  add_mem' := by
    intro f g a b z h
    change f z + g z = 0
    rw [a z h,b z h,add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro r f a z h
    change r • f z = 0
    rw [a z h,smul_zero]

variable {d : ℝ}

theorem closed (d : ℝ) : IsClosed (sources d : Set Test) := by
  let T := SchwartzMap.toBoundedContinuousFunctionCLM ℝ Plane ℝ
  have e : (sources d : Set Test) =
      ⋂ z : Plane, ⋂ (_ : z.1 ∉ Icc (0:ℝ) d), {f : Test | T f z = 0} := by
    ext f
    simp only [mem_iInter,mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ z).continuous.comp T.continuous)
      continuous_const

local instance (d : ℝ) : IsUniformAddGroup (sources d) :=
  IsUniformInducing.isUniformAddGroup (sources d).subtype ⟨rfl⟩

local instance (d : ℝ) : FirstCountableTopology (sources d) :=
  (sources d).isEmbedding_subtype.isInducing.firstCountableTopology

theorem baire (d : ℝ) : BaireSpace (sources d) := by
  have : CompleteSpace Test := SchwartzComplete.complete
  have : CompleteSpace (sources d) := (closed d).isComplete.completeSpace_coe
  have : (uniformity (sources d)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  infer_instance

def single (f : sources d) : Packet where
  length := 1
  f _ := f.val
  slab _ := by
    refine ⟨⌈d⌉₊,fun z h => ?_⟩
    have q : z.1 ∈ Icc (0:ℝ) d := by_contra fun v => h (f.property z v)
    exact ⟨q.1,q.2.trans (Nat.le_ceil d)⟩

theorem fits (f : sources d) : ThreePackets.Fits (single f) d :=
  fun _ z h => by_contra fun v => h (f.property z v)

variable {t : ℝ} (ht : Weak t)

theorem field (a : algebra ht) : Linear (fun f : Test => (state ht (a * Φ ht f) : ℂ)) := by
  have c : Continuous (fun f : Test => state ht (a * Φ ht f)) := by
    simpa using BulkDistribution.insertions ht (f := fun (_ : Unit) (f : Test) => f)
      Finset.univ (fun _ => continuous_id) a
  refine ⟨{ toFun := fun f => (state ht (a * Φ ht f) : ℂ)
            map_add' := ?_
            map_smul' := ?_
            cont := Complex.continuous_ofReal.comp c },fun _ => rfl⟩
  · intro f g
    rw [map_add,mul_add,map_add,Complex.ofReal_add]
  · intro r f
    rw [map_smul,mul_smul_comm,map_smul]
    simp [Complex.real_smul]

theorem translated (a b : Packet) (r : ℝ) :
    shifted ht (append a b) r = shifted ht a r * shifted ht b r := by
  have e := Fin.prod_univ_add (a := a.length) (b := b.length)
    (fun i => Φ ht (BulkTransport.translate (r,0) (Fin.append a.f b.f i)))
  simp only [Fin.append_left,Fin.append_right] at e
  exact e

theorem later (v : Packet) (s r : ℝ) :
    shifted ht (delay v s) r = shifted ht v (r+max 0 s) := by
  unfold shifted
  refine Finset.prod_congr rfl (fun i _ => ?_)
  congr 1
  ext z
  change v.f i (z-(r,0)-(max 0 s,0)) = v.f i (z-(r+max 0 s,0))
  rw [sub_sub]
  simp

theorem at_zero (v : Packet) : shifted ht v 0 = obs ht v := by
  unfold shifted obs
  refine Finset.prod_congr rfl (fun i _ => ?_)
  congr 1
  ext z
  exact congrArg _ (sub_zero z)

/-- A distinguished field can occur between arbitrary spectators in a packet. -/
def slot (a b : Packet) (f : sources d) := append a (append (single f) b)

def Isolated (P : sources d → Packet) : Prop :=
  ∀ r : ℝ, ∃ (a : algebra ht) (T : sources d →L[ℝ] Test), ∀ f,
    shifted ht (P f) r = a * Φ ht (T f)

theorem source (r : ℝ) (f : sources d) :
    shifted ht (single f) r = Φ ht (BulkTransport.translate (r,0) f.val) := by
  change (∏ _ : Fin 1, Φ ht (BulkTransport.translate (r,0) f.val)) = _
  simp

theorem isolate (a b : Packet) : Isolated ht (d := d) (slot a b) := by
  intro r
  refine ⟨shifted ht a r * shifted ht b r,
    (SchwartzMap.compSubConstCLM ℝ (r,0)).comp (sources d).subtypeL,fun f => ?_⟩
  rw [slot,translated,translated,source]
  change _ = _ * Φ ht (BulkTransport.translate (r,0) f.val)
  ring

theorem delay_source {P : sources d → Packet} (h : Isolated ht P) (s : ℝ) :
    Isolated ht (fun f => delay (P f) s) := by
  intro r
  obtain ⟨a,T,e⟩ := h (r+max 0 s)
  exact ⟨a,T,fun f => (later ht _ _ _).trans (e f)⟩

theorem append_left {P : sources d → Packet} (h : Isolated ht P) (a : Packet) :
    Isolated ht (fun f => append a (P f)) := by
  intro r
  obtain ⟨b,T,e⟩ := h r
  exact ⟨shifted ht a r * b,T,fun f => by rw [translated,e,mul_assoc]⟩

theorem append_right {P : sources d → Packet} (h : Isolated ht P) (a : Packet) :
    Isolated ht (fun f => append (P f) a) := by
  intro r
  obtain ⟨b,T,e⟩ := h r
  exact ⟨b * shifted ht a r,T,fun f => by rw [translated,e,mul_right_comm]⟩

variable {ι : Type} (j : ι)

theorem prepend_slabs (V : sources d → Packet) (W : sources d → List (Slab ι))
    (s : ι → ℝ) (h : Isolated ht (fun f => assemble j (V f) s (W f)))
    (l : List (Slab ι)) :
    Isolated ht (fun f => assemble j (V f) s (l ++ W f)) := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    exact delay_source ht (append_left ht (delay_source ht ih a.duration) a.fields) (s a.gap)

theorem evaluation (a : algebra ht) (T : sources d →L[ℝ] Test) :
    Linear (fun f => (state ht (a * Φ ht (T f)) : ℂ)) := by
  obtain ⟨L,e⟩ := field ht a
  exact ⟨L.comp T,fun f => e (T f)⟩

variable [Fintype ι]

theorem transfer (u : Packet) (V : sources d → Packet) (W : sources d → List (Slab ι))
    (l : List (Slab ι)) (h : ∀ s, Isolated ht (fun f => assemble j (V f) s (W f)))
    (p : FiniteEdge.Test ι) :
    Linear (fun f => law ht j (V f) u (l ++ W f) p) := by
  have := baire d
  refine ParameterTube.boundary (fun f => data ht j (V f) u (l ++ W f)) ?_ p
  intro s _
  obtain ⟨a,T,e⟩ := prepend_slabs ht j V W s (h s) l 0
  obtain ⟨L,b⟩ := evaluation ht (back ht u * a) T
  refine ⟨L,fun f => ?_⟩
  simp only [b,moment,← at_zero ht,e,mul_assoc]

theorem terminal (a b u : Packet) (l : List (Slab ι)) (p : FiniteEdge.Test ι) :
    Linear (fun f : sources d => law ht j (slot a b f) u l p) := by
  simpa only [List.append_nil] using transfer ht j (d := d) u (slot a b) (fun _ => []) l
    (fun s => delay_source ht (isolate ht a b) (s j)) p

theorem reflected (a b : Packet) :
    back ht (append a b) = back ht a * back ht b := by
  have e := Fin.prod_univ_add (a := a.length) (b := b.length)
    (fun i => Φ ht (PlaneReflection.reflect (Fin.append a.f b.f i)))
  simp only [Fin.append_left,Fin.append_right] at e
  exact e

theorem initial (a b v : Packet) (l : List (Slab ι)) (p : FiniteEdge.Test ι) :
    Linear (fun f : sources d => law ht j v (slot a b f) l p) := by
  have := baire d
  refine ParameterTube.boundary (fun f : sources d => data ht j v (slot a b f) l) ?_ p
  intro s _
  obtain ⟨L,e⟩ := evaluation ht (back ht a * back ht b * obs ht (assemble j v s l))
    (PlaneReflection.reflect.comp (sources d).subtypeL)
  refine ⟨L,fun f => ?_⟩
  have k : back ht (single f) = Φ ht (PlaneReflection.reflect f.val) := by
    change (∏ _ : Fin 1, Φ ht (PlaneReflection.reflect f.val)) = _
    simp
  simp only [e,moment,slot,reflected,k]
  change (state ht (_ * Φ ht (PlaneReflection.reflect f.val)) : ℂ) = _
  congr 2
  ring

theorem fits_append {a b : Packet} (ha : ThreePackets.Fits a d)
    (hb : ThreePackets.Fits b d) : ThreePackets.Fits (append a b) d := by
  intro i
  change Fin (a.length+b.length) at i
  change ∀ z, Fin.append a.f b.f i z ≠ 0 → 0 ≤ z.1 ∧ z.1 ≤ d
  induction i using Fin.addCases with
  | left j => rw [Fin.append_left]; exact ha j
  | right j => rw [Fin.append_right]; exact hb j

def window (i : ι) (a b : Packet) (q : 0 < d)
    (ha : ThreePackets.Fits a d) (hb : ThreePackets.Fits b d) (f : sources d) : Slab ι :=
  ⟨i,slot a b f,d,q,fits_append ha (fits_append (fits f) hb)⟩

theorem middle (i : ι) (a b v u : Packet) (l r : List (Slab ι))
    (q : 0 < d) (ha : ThreePackets.Fits a d) (hb : ThreePackets.Fits b d)
    (p : FiniteEdge.Test ι) :
    Linear (fun f => law ht j v u (l ++ window i a b q ha hb f :: r) p) := by
  refine transfer ht j u (fun _ => v) (fun f => window i a b q ha hb f :: r) l ?_ p
  intro s
  exact delay_source ht (append_right ht (isolate ht a b)
    (delay (assemble j v s r) d)) (s i)

end
end FromAxioms.ChainFields
