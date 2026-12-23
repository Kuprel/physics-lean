import math.JointFields
import physics.ChainFields

/-!
# Joint continuity in every field of every scalar packet

Each field may vary continuously in its own slab-supported Schwartz
space, with a common parameter in any first-countable space. Taking the
parameter space to be the product of the test spaces lets all fields
and the joint time test vary independently. Slab widths are fixed.
-/
namespace Theory.JointFields
open ChainFields
open BulkDistribution (Test Φ)
open FieldProducts (Packet back obs)
open BulkState (algebra state)
open PacketJoin (append delay)
open ParameterTube (Linear)
open ChainLaw (data law)
open SmearFourth (Weak)
open ScalarChain (Slab assemble)
open Filter Topology
noncomputable section

local instance (r : ℝ) : IsUniformAddGroup (sources r) :=
  IsUniformInducing.isUniformAddGroup (sources r).subtype ⟨rfl⟩

local instance (r : ℝ) : FirstCountableTopology (sources r) :=
  (sources r).isEmbedding_subtype.isInducing.firstCountableTopology

variable {d : ℝ} {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]

variable {t : ℝ} (ht : Weak t)

/-- Both the forward product and the reflected one contain a single
linear source. Fixed factors on either side are absorbed in a. -/
def Slot (P : sources d → Block d) : Prop :=
  Isolated ht (fun f => (P f).val) ∧
    ∃ (a : algebra ht) (T : sources d →L[ℝ] Test), ∀ f, back ht (P f).val = a * Φ ht (T f)

theorem first (a : Block d) : Slot ht (fun f => cons f a) := by
  refine ⟨append_right ht ?_ a.val,back ht a.val,
    PlaneReflection.reflect.comp (sources d).subtypeL,fun f => ?_⟩
  · intro r
    refine ⟨1,(SchwartzMap.compSubConstCLM ℝ (r,0)).comp (sources d).subtypeL,fun f => ?_⟩
    rw [one_mul]
    exact source ht r f
  · change back ht (append (single f) a.val) = _
    rw [reflected,mul_comm]
    have k : back ht (single f) = Φ ht (PlaneReflection.reflect f.val) := by
      change (∏ _ : Fin 1, Φ ht (PlaneReflection.reflect f.val)) = _
      simp
    rw [k]
    rfl

theorem next (f : sources d) {P : sources d → Block d} (h : Slot ht P) :
    Slot ht (fun g => cons f (P g)) := by
  obtain ⟨a,B,T,e⟩ := h
  refine ⟨append_left ht a (single f),back ht (single f)*B,T,fun g => ?_⟩
  change back ht (append (single f) (P g).val) = _
  rw [reflected,e,mul_assoc]

theorem vary (w : List C(Z,sources d)) (F : Block d → Z → ℂ)
    (a : ∀ v, Continuous (F v))
    (b : ∀ P : sources d → Block d, Slot ht P → ∀ z, Linear (fun f => F (P f) z)) :
    Continuous (fun z => F (packet w z) z) := by
  induction w generalizing F with
  | nil => exact a (empty d)
  | cons g w ih =>
    refine diagonal (fun f z => F (cons f (packet w z)) z)
      (fun z => b _ (first ht _) z) (fun f => ?_) g g.continuous
    exact ih (fun v => F (cons f v)) (fun v => a _) (fun P h => b _ (next ht f h))

variable {ι : Type} [Fintype ι] (j : ι)

theorem left {P : sources d → Block d} (h : Slot ht P)
    (v : Packet) (l : List (Slab ι)) (p : FiniteEdge.Test ι) :
    Linear (fun f => law ht j v (P f).val l p) := by
  have := baire d
  obtain ⟨_,a,T,e⟩ := h
  refine ParameterTube.boundary (fun f => data ht j v (P f).val l) ?_ p
  intro s _
  obtain ⟨L,b⟩ := evaluation ht (a * obs ht (assemble j v s l)) T
  refine ⟨L,fun f => ?_⟩
  simp only [b,ChainTube.moment,e]
  rw [mul_right_comm]

theorem right {P : sources d → Block d} (h : Slot ht P)
    (u : Packet) (l : List (Slab ι)) (p : FiniteEdge.Test ι) :
    Linear (fun f => law ht j (P f).val u l p) := by
  simpa only [List.append_nil] using
    transfer ht j u (fun f => (P f).val) (fun _ => []) l (fun s => delay_source ht h.1 (s j)) p

theorem interior {P : sources d → Block d} (h : Slot ht P) (i : ι) (hd : 0 < d)
    (v u : Packet) (l r : List (Slab ι)) (p : FiniteEdge.Test ι) :
    Linear (fun f => law ht j v u (l ++ slab i hd (P f) :: r) p) := by
  refine transfer ht j u (fun _ => v) (fun f => slab i hd (P f) :: r) l ?_ p
  intro s
  exact delay_source ht (append_right ht h.1 (delay (assemble j v s r) d)) (s i)

theorem inner (v u : Packet) (l : List (Slab ι)) (r : List (Entry ι Z))
    (p : C(Z,FiniteEdge.Test ι)) :
    Continuous (fun z => law ht j v u (l ++ slabs r z) (p z)) := by
  induction r generalizing l with
  | nil =>
    simp only [slabs,List.map_nil,List.append_nil]
    exact (law ht j v u l).continuous.comp p.continuous
  | cons a r ih =>
    refine vary ht a.fields (fun m z => law ht j v u
      (l ++ slab a.gap a.pos m :: slabs r z) (p z)) ?_ ?_
    · intro m
      simpa only [List.append_assoc,List.singleton_append] using ih (l ++ [slab a.gap a.pos m])
    · exact fun _ h z => interior ht j h a.gap a.pos v u l (slabs r z) (p z)

/-- Joint continuity for arbitrary finite numbers of fields and time
gaps. Different packets may have different fixed time supports. -/
theorem joint {e : ℝ} (v : List C(Z,sources d)) (u : List C(Z,sources e))
    (l : List (Entry ι Z)) (p : C(Z,FiniteEdge.Test ι)) :
    Continuous (fun z => law ht j (packet v z).val (packet u z).val (slabs l z) (p z)) := by
  refine vary ht v (fun a z => law ht j a.val (packet u z).val (slabs l z) (p z))
    (fun a => ?_) (fun _ h z => right ht j h (packet u z).val (slabs l z) (p z))
  refine vary ht u (fun b z => law ht j a.val b.val (slabs l z) (p z))
    (fun b => ?_) (fun _ h z => left ht j h a.val (slabs l z) (p z))
  exact inner ht j a.val b.val [] l p

end
end Theory.JointFields
