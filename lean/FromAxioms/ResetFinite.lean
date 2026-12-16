import FromAxioms.ResetBlocks
import FromAxioms.ResetPlancherel

/-!
# Exact finite restrictions of the continuum vacuum

Use the span of the filled and empty parts of all requested vectors.
Each finite test uses exact matrix elements of the same infinite
projection. No lattice approximation or assumption on the two
vacuum contractions enters this construction.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

abbrev Form := H → H → ℂ

structure Matches (M : Rep) (g p : Form) : Prop where
  anti : ∀ u v, M.create u * M.create v + M.create v * M.create u = 0
  car : ∀ u v, M.create v * star (M.create u) + star (M.create u) * M.create v =
    g u v • (1:M.A)
  pair : ∀ u v, M.ω (M.create v * star (M.create u)) = p u v

theorem trivial_matches : Matches baseRep 0 0 := by
  constructor
  · intro _ _
    change (0:ℂ) * 0 + 0 * 0 = 0
    simp
  · intro _ _
    change (0:ℂ) * star 0 + star 0 * 0 = (0:ℂ) • (1:ℂ)
    simp
  · intro _ _
    change (0:ℂ) * star 0 = 0
    simp

theorem Matches.extend {M : Rep} {g p : Form} (h : Matches M g p)
    (b : Bool) (row : H →ₗ[ℂ] ℂ) :
    Matches (extendRep M b row)
      (fun u v => row v * conj (row u) + g u v)
      (fun u v => (if b then row v * conj (row u) else 0) + p u v) := by
  constructor
  · exact fun u v => step_anti b _ _ _ _ (h.anti u v)
  · intro u v
    change step b (M.create v) (row v) * star (step b (M.create u) (row u)) +
      star (step b (M.create u) (row u)) * step b (M.create v) (row v) =
      (row v * conj (row u) + g u v) • (1:Block M.A)
    rw [step_star,step_car,h.car]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_smul,add_comm]
  · intro u v
    change M.ω ((step b (M.create v) (row v) * star (step b (M.create u) (row u))) 0 0) = _
    rw [step_top,map_add,map_smul,M.unit,h.pair,smul_eq_mul,mul_one,add_comm]

theorem sum_rep {ι : Type} (s : Finset ι) (row : ι → H →ₗ[ℂ] ℂ) (occ : ι → Bool) :
    ∃ M : Rep, Matches M (fun u v => ∑ i ∈ s, row i v * conj (row i u))
      (fun u v => ∑ i ∈ s, if occ i then row i v * conj (row i u) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨baseRep,by simpa using (show Matches baseRep (fun _ _ => 0) (fun _ _ => 0) from trivial_matches)⟩
  | @insert i s hi ih =>
    obtain ⟨M,h⟩ := ih
    exact ⟨_,by simpa only [Finset.sum_insert hi] using h.extend (occ i) (row i)⟩

def vacuumPair (u v : H) := ⟪u,filled v⟫_ℂ

structure VacuumOn (M : Rep) (S : Set H) : Prop where
  anti : ∀ u v, M.create u * M.create v + M.create v * M.create u = 0
  car : ∀ u ∈ S, ∀ v ∈ S, M.create v * star (M.create u) + star (M.create u) * M.create v =
    ⟪u,v⟫_ℂ • (1:M.A)
  pair : ∀ u ∈ S, ∀ v ∈ S, M.ω (M.create v * star (M.create u)) = vacuumPair u v


def projection : H →ₗ[ℂ] H where
  toFun := filled
  map_add' := filled_add
  map_smul' := filled_smul

theorem rows (S : Set H) (hs : S.Finite) (P : H →ₗ[ℂ] H) :
    ∃ (n : ℕ) (r : Fin n → H →ₗ[ℂ] ℂ), ∀ u ∈ S, ∀ v ∈ S,
      ∑ i, r i v * conj (r i u) = ⟪P u,P v⟫_ℂ := by
  let V := Submodule.span ℂ (P '' S)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (hs.image P)
  let B := stdOrthonormalBasis ℂ V
  let r := fun i => (innerSL ℂ (B i : H)).toLinearMap.comp P
  have hv (u : H) (hu : u ∈ S) : P u ∈ V :=
    Submodule.subset_span (mem_image_of_mem P hu)
  refine ⟨_,r,fun u hu v hw => ?_⟩
  refine Eq.trans ?_ (B.sum_inner_mul_inner ⟨P u,hv u hu⟩ ⟨P v,hv v hw⟩)
  apply Finset.sum_congr rfl
  intro i _
  change ⟪(B i:H),P v⟫_ℂ * conj ⟪(B i:H),P u⟫_ℂ = ⟪P u,(B i:H)⟫_ℂ * ⟪(B i:H),P v⟫_ℂ
  rw [inner_conj_symm,mul_comm]

theorem finite_vacuum (S : Set H) (hs : S.Finite) : ∃ M : Rep, VacuumOn M S := by
  obtain ⟨n,r,hr⟩ := rows S hs projection
  obtain ⟨m,t,ht⟩ := rows S hs (LinearMap.id - projection)
  let w : Fin n ⊕ Fin m → H →ₗ[ℂ] ℂ := Sum.elim r t
  let b : Fin n ⊕ Fin m → Bool := Sum.elim (fun _ => true) (fun _ => false)
  obtain ⟨M,h⟩ := sum_rep Finset.univ w b
  have hf (u v : H) : ⟪filled u,filled v⟫_ℂ = ⟪u,filled v⟫_ℂ := by rw [filled_sym,filled_idem]
  refine ⟨M,h.anti,?_,?_⟩
  · intro u hu v hv
    rw [h.car,Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,hr u hu v hv,ht u hu v hv,
      LinearMap.sub_apply,LinearMap.id_apply,projection,LinearMap.coe_mk,AddHom.coe_mk,
      inner_sub_left,inner_sub_right,hf,filled_sym]
    congr 1
    abel
  · intro u hu v hv
    rw [h.pair,Fintype.sum_sum_type]
    simp only [w,b,Sum.elim_inl,Sum.elim_inr,↓reduceIte,Bool.false_eq_true,
      Finset.sum_const_zero,add_zero,hr u hu v hv]
    exact hf _ _


end
end FromAxioms.LocalReset
