import math.MovingChains
import physics.JointFields

/-!
# Joint spacetime distributions for translated scalar profiles

Each field is assigned a label and a fixed Euclidean slab profile.
Its spatial displacement can be independent of every other displacement.
An arbitrary joint Schwartz function tests the spatial positions and
all relative real times. This construction keeps the profiles and the
positive slab widths fixed.
-/
namespace Theory.MovingChains
open ChainFields
open JointFields (Block)
open FieldProducts (Packet obs back shifted)
open PacketJoin (append delay join)
open ScalarChain (Slab assemble)
open BulkDistribution (Test Φ)
open BulkState (state)
open FiniteIdentity (Distribution)
open ChainLaw (law data)
open SmearFourth (Weak)
open Filter Topology MeasureTheory
noncomputable section

variable {κ ι σ : Type} {d : ℝ}

variable {t : ℝ} (ht : Weak t)

theorem forward (f : κ → sources d) (l : List κ) (r c : ℝ) :
    shifted ht (pack (c • f) l).val r = c^l.length • shifted ht (pack f l).val r := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change shifted ht (append (single (c • f a)) (pack (c • f) l).val) r =
      c^(l.length+1) • shifted ht (append (single (f a)) (pack f l).val) r
    rw [translated,translated,ih,source,source,pow_succ']
    have j : BulkTransport.translate (r,0) (c • f a).val =
        c • BulkTransport.translate (r,0) (f a).val :=
      map_smul (SchwartzMap.compSubConstCLM ℝ (r,0)) c (f a).val
    rw [j,map_smul,smul_mul_smul_comm]

theorem backward (f : κ → sources d) (l : List κ) (c : ℝ) :
    back ht (pack (c • f) l).val = c^l.length • back ht (pack f l).val := by
  have j (a : sources d) : back ht (single a) = Φ ht (PlaneReflection.reflect a.val) := by
    change (∏ _ : Fin 1, Φ ht (PlaneReflection.reflect a.val)) = _
    simp
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change back ht (append (single (c • f a)) (pack (c • f) l).val) =
      c^(l.length+1) • back ht (append (single (f a)) (pack f l).val)
    rw [reflected,reflected,ih,j,j,pow_succ',Submodule.coe_smul_of_tower,
      map_smul,map_smul,smul_mul_smul_comm]

variable (j : ι) (hd : 0 < d) (v u : List κ) (l : List (ι × List κ))

theorem body_scale (f : κ → sources d) (s : ι → ℝ) (c r : ℝ) :
    shifted ht (body j hd v l (c • f) s) r =
      c^(count l + v.length) • shifted ht (body j hd v l f s) r := by
  induction l generalizing r with
  | nil =>
    simp only [body,slabs,List.map_nil,assemble,later,count,zero_add]
    exact forward ht f v _ c
  | cons a l ih =>
    have expand (g : κ → sources d) : body j hd v (a::l) g s =
        delay (append (pack g a.2).val (delay (body j hd v l g s) d)) (s a.1) := rfl
    rw [expand,expand,later,later,translated,translated,later,later,ih,forward,count,
      Nat.add_assoc,smul_mul_smul_comm,← pow_add]

variable [Fintype ι]

def W (f : κ → sources d) : Distribution ι :=
  law ht j (pack f v).val (pack f u).val (slabs hd f l)

theorem scale (f : κ → sources d) (c : ℝ) :
    W ht j hd v u l (c • f) =
      ((c^(u.length + (count l + v.length)) : ℝ) : ℂ) • W ht j hd v u l f := by
  refine FiniteIdentity.unique
    (data ht j (pack (c • f) v).val (pack (c • f) u).val (slabs hd (c • f) l))
    (FiniteIdentity.scale _ (data ht j (pack f v).val (pack f u).val (slabs hd f l))) ?_
  intro s _
  change (state ht (back ht (pack (c • f) u).val * obs ht (body j hd v l (c • f) s)) : ℂ) =
    _ * (state ht (back ht (pack f u).val * obs ht (body j hd v l f s)) : ℂ)
  rw [← at_zero ht,← at_zero ht,body_scale,backward,smul_mul_smul_comm,
    ← pow_add,map_smul,smul_eq_mul,Complex.ofReal_mul]

local instance (r : ℝ) : FirstCountableTopology (sources r) :=
  (sources r).isEmbedding_subtype.isInducing.firstCountableTopology

theorem family [Fintype κ] :
    MixedTesting.Family (W ht j hd v u l) (u.length + (count l + v.length)) := by
  constructor
  · have c := JointFields.joint ht j (fields ι d v) (fields ι d u) (entries hd l)
      (⟨Prod.snd,continuous_snd⟩ : C(Params κ ι d,FiniteEdge.Test ι))
    simp only [inputs,windows] at c
    exact c
  · intro f c p _
    rw [scale,smul_apply]
    simp only [Complex.real_smul,smul_eq_mul]

/-- One distribution for the independent spatial positions and relative
real times. All fields may have distinct profiles or share labels. -/
theorem spacetime [Fintype κ] [Fintype σ] (i : κ → σ) (f : κ → sources d) :
    ∃ L : MixedTesting.Test σ ι →L[ℂ] ℂ, ∀ p,
      Integrable (fun x => W ht j hd v u l (shiftedFields i f x) (SchwartzSlice.slice x p)) ∧
      L p = ∫ x, W ht j hd v u l (shiftedFields i f x) (SchwartzSlice.slice x p) := by
  have h := family ht j hd v u l
  obtain ⟨L,a⟩ := MixedTesting.distribution h (positions i f) (slow i f)
  exact ⟨L,fun p => ⟨MixedTesting.finite h (positions i f) (slow i f) p,a p⟩⟩

end
end Theory.MovingChains
