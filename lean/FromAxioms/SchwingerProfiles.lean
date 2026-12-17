import FromAxioms.SchwingerTube
import FromAxioms.SchwingerBoxes
import FromAxioms.JointFields

/-!
# The four-point function with three independent time differences

Each of the four fields has its own slab width and Schwartz profile.
The first is reflected. Omitting fields leaves the corresponding time
intervals in the chain, so every pairing uses the same three variables.
-/
namespace FromAxioms.SchwingerProfiles
open Filter Topology
open BulkDistribution (Plane Test Φ)
open BulkState (algebra state)
open ChainFields (sources single)
open FieldProducts (obs shifted back)
open PlaneReflection (reflect)
open ThreePackets (shift)
open JointFields (Block)
open SchwingerDefect (two connected)
open SchwingerTube (Continues)
open SmearFourth (Weak)
noncomputable section

abbrev Gaps := Fin 3 → ℝ

structure Profile where
  width : Fin 4 → ℝ
  pos : ∀ i, 0 < width i
  f : ∀ i, sources (width i)

variable (P : Profile) (σ : Fin 4 → Bool) {t : ℝ} (ht : Weak t)

def positions (s : Gaps) : Fin 4 → Test :=
  ![reflect (P.f 0).val,shift (s 0) (P.f 1).val,
    shift (s 0 + P.width 1 + s 1) (P.f 2).val,
    shift (s 0 + P.width 1 + s 1 + P.width 2 + s 2) (P.f 3).val]

def block {d : ℝ} (f : sources d) (b : Bool) : Block d :=
  if b then ⟨single f,ChainFields.fits f⟩ else JointFields.empty d

def slot (i : Fin 4) := block (P.f i) (σ i)

def slabs : List (ScalarChain.Slab (Fin 3)) :=
  [JointFields.slab 0 (P.pos 1) (slot P σ 1),JointFields.slab 1 (P.pos 2) (slot P σ 2)]

def moment :=
  ChainTube.moment ht (2 : Fin 3) (slot P σ 3).val (slot P σ 0).val (slabs P σ)

theorem continuation : Continues (moment P σ ht) := SchwingerTube.chain ht _ _ _ _

theorem initial {d : ℝ} (f : sources d) (b : Bool) :
    back ht (block f b).val = if b then Φ ht (reflect f.val) else 1 := by
  cases b
  · exact Finset.prod_of_isEmpty (ι := Fin 0) _
  · exact Fin.prod_univ_one (fun _ : Fin 1 => Φ ht (reflect f.val))

theorem delayed {d : ℝ} (f : sources d) (b : Bool) (r : ℝ) :
    shifted ht (block f b).val r = if b then Φ ht (shift r f.val) else 1 := by
  cases b
  · exact Finset.prod_of_isEmpty (ι := Fin 0) _
  · exact ChainFields.source ht r f

theorem expand {s : Gaps} (h : ∀ i, 0 < s i) :
    moment P σ ht s = (state ht (∏ i, if σ i then Φ ht (positions P s i) else 1) : ℂ) := by
  let v := (slot P σ 3).val
  let u := (slot P σ 0).val
  let w := ScalarChain.assemble (2 : Fin 3) v s (slabs P σ)
  change (state ht (back ht u * obs ht w) : ℂ) = _
  rw [← ChainFields.at_zero]
  have e : shifted ht w 0 =
      shifted ht (slot P σ 1).val (s 0) *
        (shifted ht (slot P σ 2).val (s 0 + P.width 1 + s 1) *
         shifted ht (slot P σ 3).val (s 0 + P.width 1 + s 1 + P.width 2 + s 2)) := by
    simp only [w,slabs,ScalarChain.assemble,JointFields.slab,PacketJoin.join,
      ChainFields.later,ChainFields.translated,max_eq_right (P.pos _).le,
      max_eq_right (h _).le,zero_add,v]
  rw [e]
  simp only [u,slot,initial,delayed,Fin.prod_univ_succ,Finset.prod_of_isEmpty,mul_one]
  rfl

def mask (S : Finset (Fin 4)) (i : Fin 4) : Bool := decide (i ∈ S)

theorem subset (S : Finset (Fin 4)) :
    Continues (fun s => (state ht (∏ i ∈ S, Φ ht (positions P s i)) : ℂ)) := by
  refine (continuation P (mask S) ht).congr fun s h => ?_
  rw [expand P (mask S) ht h]
  have k : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  simp only [mask,decide_eq_true_eq,← Finset.prod_filter,k]

theorem pair (i j : Fin 4) (p : i ≠ j) :
    Continues (fun s => (two ht (positions P s i) (positions P s j) : ℂ)) := by
  have h := subset P ht {i,j}
  simpa only [Finset.prod_insert (Finset.notMem_singleton.mpr p),Finset.prod_singleton,two] using h

def cumulant (s : Gaps) : ℂ := (connected ht (positions P s) : ℂ)

/-- All three independent gaps enter the holomorphic function before
any real boundary distribution is taken. -/
theorem analytic : Continues (cumulant P ht) := by
  have a := subset P ht Finset.univ
  have b := (pair P ht 0 1 (by decide)).mul (pair P ht 2 3 (by decide))
  have c := (pair P ht 0 2 (by decide)).mul (pair P ht 3 1 (by decide))
  have d := (pair P ht 0 3 (by decide)).mul (pair P ht 1 2 (by decide))
  refine (((a.sub b).sub c).sub d).congr ?_
  intro s _
  simp only [Pi.sub_apply,Pi.mul_apply,cumulant,connected,Complex.ofReal_sub,
    Complex.ofReal_add,SchwingerDefect.pairing,Complex.ofReal_mul,sub_sub]
  rfl

end
end FromAxioms.SchwingerProfiles
