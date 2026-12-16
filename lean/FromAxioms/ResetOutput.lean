import FromAxioms.ResetFinite
import FromAxioms.ResetSwap

/-!
# The two output states of the same local fermion gate

Restrict the continuum covariance to any finite family of test
vectors, including the reset mode. We obtain a normalized positive
matrix functional both before and after discarding the auxiliary
mode. These are exact realisations for every finite family.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

def rest (f u : H) := u - ⟪f,u⟫_ℂ • f

def prepared (f : H) (b : Bool) (u v : H) :=
  vacuumPair (rest f u) (rest f v) + ⟪f,v⟫_ℂ * ⟪u,f⟫_ℂ * (if b then 1 else 0)

theorem rest_perp {f : H} (hf : ⟪f,f⟫_ℂ = 1) (u : H) : ⟪f,rest f u⟫_ℂ = 0 := by
  rw [rest,inner_sub_right,inner_smul_right,hf,mul_one,sub_self]

def lowerOp (M : Rep) (f : H) := star (M.create f)

namespace VacuumOn
variable {M : Rep} {S : Set H} {f u v : H} (h : VacuumOn M S)
include h

theorem mode (hf : f ∈ S) (hn : ⟪f,f⟫_ℂ = 1) : Mode (lowerOp M f) := by
  have h₁ := h.anti f f
  have h₂ := h.car f hf f hf
  rw [hn,one_smul] at h₂
  have hz : M.create f * M.create f = 0 := by
    have h₃ := congrArg (fun z => (1/2:ℂ) • z) h₁
    rw [smul_zero] at h₃
    refine Eq.trans ?_ h₃
    module
  exact (show Mode (M.create f) from ⟨hz,h₂⟩).dual

theorem away (hf : f ∈ S) (hu : u ∈ S) (ho : ⟪f,u⟫_ℂ = 0) :
    apart (lowerOp M f) (M.create u) ∧ apart (lowerOp M f) (lowerOp M u) := by
  have ha := h.car f hf u hu
  rw [ho,zero_smul] at ha
  have hb := h.anti f u
  have hc := congrArg star ha
  have hd := congrArg star hb
  simp only [star_add,star_mul,star_star,star_zero] at hc hd
  unfold apart lowerOp
  rw [star_star]
  exact ⟨⟨eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ha),eq_neg_of_add_eq_zero_left hb⟩,
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hd),
    eq_neg_of_add_eq_zero_left hc⟩

theorem output (hf : f ∈ S) (hn : ⟪f,f⟫_ℂ = 1) (hu : rest f u ∈ S) (hv : rest f v ∈ S)
    (b : Bool) :
    M.ω (reset (lowerOp M f) b (M.create v * lowerOp M u)) = prepared f b u v := by
  have hx := (h.away hf hv (rest_perp hn v)).1
  have hy := (h.away hf hu (rest_perp hn u)).2
  have hh := (h.mode hf hn).covariance b _ _ hx hy ⟪f,v⟫_ℂ ⟪u,f⟫_ℂ
  have h₁ : M.create (rest f v) + ⟪f,v⟫_ℂ • star (lowerOp M f) = M.create v := by
    rw [rest,map_sub,map_smul,lowerOp,star_star,sub_add_cancel]
  have h₂ : lowerOp M (rest f u) + ⟪u,f⟫_ℂ • lowerOp M f = lowerOp M u := by
    simp only [lowerOp,rest,map_sub,map_smul,star_sub,star_smul,Complex.star_def,
      inner_conj_symm,sub_add_cancel]
  rw [h₁,h₂] at hh
  rw [hh,map_add,map_smul,smul_eq_mul,prepared]
  unfold lowerOp
  rw [h.pair _ hu _ hv]
  cases b <;> simp [M.unit]

end VacuumOn

theorem reduced_positive {M : Rep} {a : M.A} (h : Mode a) (b : Bool) (Z : M.A) :
    ∃ t : ℝ, 0 ≤ t ∧ M.ω (reset a b (star Z * Z)) = t := by
  rw [← (dilation h b).2.2]
  let j : Fin 2 := if b then 1 else 0
  have he (i : Fin 2) := M.pos (Z * swapGate a i j)
  obtain ⟨s,hs,hX⟩ := he 0
  obtain ⟨t,ht,hY⟩ := he 1
  simp only [star_mul,mul_assoc] at hX hY
  refine ⟨s+t,add_nonneg hs ht,?_⟩
  change M.ω (∑ i, star (swapGate a i j) * (star Z * Z) * swapGate a i j) = _
  rw [Fin.sum_univ_two,map_add,Complex.ofReal_add]
  simp only [mul_assoc,hX,hY]

def tests (f : H) (S : Set H) := insert f (S ∪ rest f '' S)

theorem simultaneous (f : H) (hn : ⟪f,f⟫_ℂ = 1) (S : Set H) (hs : S.Finite) :
    ∃ M : Rep, VacuumOn M (tests f S) ∧ Mode (lowerOp M f) ∧
      ∀ b, reset (lowerOp M f) b 1 = 1 ∧
      (∀ Z, ∃ t : ℝ, 0 ≤ t ∧ M.ω (reset (lowerOp M f) b (star Z*Z)) = t) ∧
      (∀ u ∈ S, ∀ v ∈ S, M.ω (reset (lowerOp M f) b (M.create v * lowerOp M u)) =
        prepared f b u v) := by
  obtain ⟨M,h⟩ := finite_vacuum (tests f S) ((hs.union (hs.image (rest f))).insert f)
  have hf : f ∈ tests f S := mem_insert _ _
  have ht := h.mode hf hn
  have hi {u} (hu : u ∈ S) : rest f u ∈ tests f S :=
    mem_insert_of_mem _ (Or.inr (mem_image_of_mem _ hu))
  exact ⟨M,h,ht,fun b => ⟨ht.unital b,reduced_positive (M := M) ht b,
    fun _ hu _ hv => h.output hf hn (hi hu) (hi hv) b⟩⟩


end
end FromAxioms.LocalReset
