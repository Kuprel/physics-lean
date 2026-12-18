import math.EinsteinTraceFree

/-!
# Finite null-direction tests for a symmetric tensor

One negative, n positive directions. Two tests along each axis and one
per unordered pair suffice. The numbers 3, 4, 5 keep all rays rational.
The tests only identify a tensor up to a multiple of the metric.
-/
namespace Theory.EinsteinGeometry.Null
noncomputable section
open Matrix Curvature FirstOrderAction

variable {n : ℕ}

abbrev Label (n : ℕ) := Fin n ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}
abbrev Vec (n : ℕ) := Fin (n+1) → ℝ
abbrev Form (n : ℕ) := Mat (n+1) ℝ

def metric (n : ℕ) : Form n := diagonal fun i => if i = 0 then -1 else 1

def ray : Label n → Vec n
  | .inl i => Pi.single 0 1 + Pi.single i.succ 1
  | .inr (.inl i) => Pi.single 0 1 + Pi.single i.succ (-1)
  | .inr (.inr ⟨(i,j),_⟩) => Pi.single 0 5 + Pi.single i.succ 3 + Pi.single j.succ 4

theorem nine : Fintype.card (Label 3) = 9 := by decide

def sample {ι : Type*} (v : ι → Vec n) : Form n →ₗ[ℝ] (ι → ℝ) where
  toFun T := fun i => v i ⬝ᵥ (T *ᵥ v i)
  map_add' S T := by ext i; simp [add_mulVec,dotProduct_add]
  map_smul' a T := by ext i; simp [smul_mulVec,dotProduct_smul]

theorem sample_ray (T : Form n) (i : Fin n) :
    sample ray T (.inl i) = T 0 0 + T 0 i.succ + T i.succ 0 + T i.succ i.succ ∧
    sample ray T (.inr (.inl i)) = T 0 0 - T 0 i.succ - T i.succ 0 + T i.succ i.succ := by
  simp [sample,ray,add_dotProduct,single_dotProduct,mulVec_add,mulVec_single]
  constructor <;> ring

theorem sample_pair (T : Form n) (i j : Fin n) (h : i < j) :
    sample ray T (.inr (.inr ⟨(i,j),h⟩)) =
      25 * T 0 0 + 9 * T i.succ i.succ + 16 * T j.succ j.succ +
      15 * (T 0 i.succ + T i.succ 0) + 20 * (T 0 j.succ + T j.succ 0) +
      12 * (T i.succ j.succ + T j.succ i.succ) := by
  simp [sample,ray,add_dotProduct,single_dotProduct,mulVec_add,mulVec_single]
  ring

theorem null : sample ray (metric n) = 0 := by
  funext k
  change sample ray (metric n) k = 0
  rcases k with i | i | ⟨⟨i,j⟩,h⟩
  · rw [(sample_ray _ _).1]
    norm_num [metric,diagonal_apply,Ne.symm (Fin.succ_ne_zero _)]
  · rw [(sample_ray _ _).2]
    norm_num [metric,diagonal_apply,Ne.symm (Fin.succ_ne_zero _)]
  · rw [sample_pair]
    norm_num [metric,diagonal_apply,Ne.symm (Fin.succ_ne_zero _),ne_of_lt h,ne_of_gt h]

theorem nonzero (k : Label n) : ray k ≠ 0 := by
  intro h
  have e := congrFun h 0
  rcases k with i | i | ⟨⟨i,j⟩,h⟩ <;> norm_num [ray,Pi.single_apply,Ne.symm (Fin.succ_ne_zero _)] at e

/-- The kernel is exactly the metric line. No assumption is made
about the tensor away from this one point. -/
theorem kernel {T : Form n} (hT : T.IsSymm) :
    sample ray T = 0 ↔ T = (-T 0 0) • metric n := by
  constructor
  · intro h
    have axial (i : Fin n) : T 0 i.succ = 0 ∧ T i.succ i.succ = -T 0 0 := by
      obtain ⟨p,m⟩ := sample_ray T i
      rw [h,Pi.zero_apply,hT.apply 0 i.succ] at p m
      constructor <;> linarith
    have diagonal' (i j : Fin n) (hij : i < j) : T i.succ j.succ = 0 := by
      have e := sample_pair T i j hij
      rw [h,Pi.zero_apply,hT.apply 0 i.succ,hT.apply 0 j.succ,hT.apply i.succ j.succ] at e
      linarith [(axial i).1,(axial j).1,(axial i).2,(axial j).2]
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp [metric]
    · simp [metric,Ne.symm (Fin.succ_ne_zero _),(axial _).1]
    · rw [hT.apply 0 _]
      simp [metric,(axial _).1]
    · rename_i i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [metric,h.ne,diagonal' i j h]
      · simp [metric,(axial _).2]
      · rw [hT.apply j.succ _]
        simp [metric,h.ne',diagonal' j i h]
  · intro e
    rw [e,map_smul,null,smul_zero]

theorem vanishing {T : Form n} (hT : T.IsSymm) :
    sample ray T = 0 ↔ ∃ b : ℝ, T = b • metric n :=
  ⟨fun h => ⟨_,(kernel hT).mp h⟩,by rintro ⟨b,rfl⟩; rw [map_smul,null,smul_zero]⟩

end
end Theory.EinsteinGeometry.Null
