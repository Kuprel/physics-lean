import math.BosonLadder

/-!
# Coherent tests for the maximal ladder operators
-/
namespace Theory.FiniteBosons
open Complex DiagonalEnergy Filter
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

variable {ι : Type*} [DecidableEq ι] {i : ι} {x y u v : Fock ι}

theorem adjoint (h : Raises i x y) (k : Lowers i u v) :
    ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ := by
  have reindex : HasSum (fun n => ⟪y (inc i n),u (inc i n)⟫_ℂ) ⟪y,u⟫_ℂ := by
    refine ((inc_injective i).hasSum_iff (f := fun n => ⟪y n,u n⟫_ℂ) ?_).mpr
      (lp.hasSum_inner y u)
    intro n hn
    rw [h,up_zero _ _ hn,inner_zero_left]
  apply reindex.unique
  convert! lp.hasSum_inner (𝕜 := ℂ) x v using 1
  funext n
  rw [h,up_inc,k,down,RCLike.inner_apply,RCLike.inner_apply,map_mul,root_real]
  ring

variable [Fintype ι]

theorem raises_ket (i : ι) (n : Counts ι) :
    Raises i (ket n 1) (ket (inc i n) (root (n i+1))) := by
  intro m
  by_cases h : m ∈ Set.range (inc i)
  · obtain ⟨p,rfl⟩ := h
    rw [up_inc]
    by_cases e : p = n
    · subst p
      simp [ket]
    simp [ket,lp.single_apply,e,(inc_injective i).eq_iff]
  rw [up_zero _ _ h]
  simp [ket,lp.single_apply,Pi.single_eq_of_ne (show m ≠ inc i n from fun e => h ⟨n,e.symm⟩)]

theorem lowers_iff : Lowers i u v ↔
    ∀ x y, Raises i x y → ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ := by
  refine ⟨fun h _ _ k => adjoint k h,?_⟩
  intro h n
  have e := h _ _ (raises_ket i n)
  simpa [ket,lp.inner_single_left,RCLike.inner_apply,root_real,down,mul_comm] using e.symm

theorem up_sum (i : ι) (x : Fock ι) (z : ι → ℂ) :
    HasSum (fun n => (weight n * up i x n) * mono z n)
      (z i * ⟪exponential (fun j => conj (z j)),x⟫_ℂ) := by
  refine ((inc_injective i).hasSum_iff ?_).mp ?_
  · intro n hn
    rw [up_zero _ _ hn,mul_zero,zero_mul]
  convert! (evaluation x z).mul_left (z i) using 1
  funext n
  rw [Function.comp_apply,up_inc,← mul_assoc,weight_inc,mono_inc]
  ring

theorem raises_iff : Raises i x y ↔
    ∀ z, ⟪exponential z,y⟫_ℂ = conj (z i) * ⟪exponential z,x⟫_ℂ := by
  constructor
  · intro h z
    unfold Raises at h
    have e := (evaluation y (fun j => conj (z j)))
    simp only [h,conj_conj] at e
    have g := up_sum i x (fun j => conj (z j))
    simp only [conj_conj] at g
    exact e.unique g
  intro h n
  have hs (z : ι → ℂ) := (evaluation y z).sub (up_sum i x z)
  have e := unique_coeff (fun m => weight m * (y m - up i x m)) (fun z => by
    have a := hs z
    simp only [h,conj_conj,sub_self] at a
    simpa only [mul_sub,sub_mul] using a) n
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (weight_ne n))

end
end Theory.FiniteBosons
