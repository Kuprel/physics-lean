import math.TracelessPowers

/-!
# Trace products at fixed charge

Use lists before sorting or quotienting by permutations. The charge
projection keeps just the products whose parts sum to the desired
degree. The finite bound on generators comes from the matrix side.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open MvPolynomial Submodule
variable {n p : ℕ}

def allowedParts (n : ℕ) (ks : List ℕ) : Prop := ∀ k ∈ ks, 2 ≤ k ∧ k ≤ n

def tracesFor (n : ℕ) (ks : List ℕ) := (ks.map (matrixPower n)).prod

def parts (n : ℕ) (ks : List ℕ) := (ks.map (particlePower n)).prod * sea n

theorem parts_cons (n k : ℕ) (ks : List ℕ) :
    parts n (k::ks) = particlePower n k * parts n ks := by
  simp [parts,mul_assoc]

theorem single_part (n p : ℕ) : parts n [p] = particlePower n p * sea n := by
  simp [parts]

theorem restrict_parts (n : ℕ) (ks : List ℕ) : radial (tracesFor n ks) = parts n ks := by
  simp [radial,tracesFor,parts,map_list_prod,List.map_map,Function.comp_def,restrict_power]

theorem parts_grade (n : ℕ) (ks : List ℕ) :
    (parts n ks).IsHomogeneous (ks.sum + ground n) := by
  induction ks with
  | nil => simpa [parts] using sea_homogeneous n
  | cons k ks h =>
    rw [parts_cons,List.sum_cons,add_assoc]
    exact (particle_homogeneous n k).mul h

def graded (n p : ℕ) := span ℂ
  {f | ∃ ks : List ℕ, allowedParts n ks ∧ ks.sum = p ∧ parts n ks = f}

def plural (n p : ℕ) := span ℂ
  {f | ∃ ks : List ℕ, allowedParts (p-1) ks ∧ ks.sum = p ∧ parts n ks = f}

variable [NeZero n]

theorem tracesFor_mem (ks : List ℕ) : tracesFor n ks ∈ singlets n := by
  induction ks with
  | nil => exact one_mem _
  | cons k ks h => exact mul_mem (power_mem _) h

theorem parts_mem (ks : List ℕ) : parts n ks ∈ relative n := by
  rw [← restrict_parts]
  exact radial_mem (tracesFor_mem _)

theorem products_span {f : Poly (Entry n)} (hf : f ∈ singlets n) :
    f ∈ span ℂ {g | ∃ ks, allowedParts n ks ∧ tracesFor n ks = g} := by
  let S := span ℂ {g | ∃ ks, allowedParts n ks ∧ tracesFor n ks = g}
  have power (i : Fin (n-1)) (q : Poly (Entry n)) (hq : q ∈ S) :
      matrixPower n (i.val+2) * q ∈ S := by
    induction hq using Submodule.span_induction with
    | mem g h =>
      obtain ⟨ks,hks,rfl⟩ := h
      refine subset_span ⟨(i.val+2)::ks,?_,rfl⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|a
      · omega
      exact hks k a
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ a b => rw [mul_add]; exact S.add_mem a b
    | smul a x _ h => rw [mul_smul_comm]; exact S.smul_mem a h
  have stable : ∀ q ∈ S, f * q ∈ S := by
    rw [generators_finite, finiteTraces] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f h =>
      obtain ⟨i,rfl⟩ := h
      exact power i
    | algebraMap c =>
      intro q h
      rw [← Algebra.smul_def]
      exact S.smul_mem c h
    | add f g _ _ a b =>
      intro q h
      rw [add_mul]
      exact S.add_mem (a _ h) (b _ h)
    | mul f g _ _ a b =>
      intro q h
      rw [mul_assoc]
      exact a _ (b _ h)
  simpa only [mul_one] using stable 1 (subset_span ⟨[],by simp [allowedParts],rfl⟩)

theorem graded_span {q : Poly (Fin n)} (hq : q ∈ relative n)
    (hg : q.IsHomogeneous (p + ground n)) : q ∈ graded n p := by
  rw [← homogeneousComponent_eq_self hg]
  obtain ⟨f,hf,rfl⟩ := (relative_iff.mp hq).exists
  clear hg hq
  have h := products_span hf
  clear hf
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨ks,hks,rfl⟩ := hf
    rw [restrict_parts,homogeneousComponent_of_mem (parts_grade _ _)]
    split
    next e => exact subset_span ⟨ks,hks,by omega,rfl⟩
    next => exact zero_mem _
  | zero => simp [radial]
  | add x y _ _ a b =>
    rw [show radial (x+y) = radial x + radial y by simp [radial,add_mul],map_add]
    exact add_mem a b
  | smul c f _ h =>
    rw [show radial (c • f) = c • radial f by simp [radial],map_smul]
    exact (graded _ _).smul_mem _ h

end
end Theory.MatrixOscillator.Slater
