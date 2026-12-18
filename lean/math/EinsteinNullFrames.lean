import math.EinsteinNullSharp

/-!
# Null tests in an arbitrary Lorentz frame

The single matrix identity for a frame implies invertibility.
Every statement here is pointwise. No differentiability of a frame
is required to transfer the tests to a varying metric.
-/
namespace Theory.EinsteinGeometry.Null
noncomputable section
open Matrix
variable {n : ℕ} {g E : Form n}

theorem metric_mul : metric n * metric n = 1 := by
  rw [metric,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  split <;> simp

def Frame (g E : Form n) := Eᵀ * g * E = metric n

theorem Frame.inverse (h : Frame g E) : ∃ F : Form n, F * E = 1 ∧ E * F = 1 := by
  have w : metric n * (Eᵀ * g) * E = 1 := by rw [Matrix.mul_assoc,h,metric_mul]
  exact ⟨_,w,mul_eq_one_comm.mp w⟩

theorem Frame.cancel (h : Frame g E) :
    Function.Injective (fun T : Form n => Eᵀ * T * E) := by
  obtain ⟨F,_,hF⟩ := h.inverse
  have undo (T : Form n) : Fᵀ * (Eᵀ * T * E) * F = T := by
    rw [Matrix.mul_assoc Fᵀ, Matrix.mul_assoc (Eᵀ * T),hF,mul_one,← Matrix.mul_assoc,← transpose_mul,hF,
      transpose_one,one_mul]
  intro T S e
  exact (undo T).symm.trans ((congrArg (fun v => Fᵀ * v * F) e).trans (undo S))

def directions (E : Form n) (k : Label n) : Vec n := E *ᵥ ray k

theorem readings (E T : Form n) :
    sample (directions E) T = sample ray (Eᵀ * T * E) := by
  ext k
  change (E *ᵥ ray k) ⬝ᵥ (T *ᵥ (E *ᵥ ray k)) = ray k ⬝ᵥ ((Eᵀ * T * E) *ᵥ ray k)
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec _ Eᵀ,vecMul_transpose]

theorem Frame.is_null (h : Frame g E) : sample (directions E) g = 0 := by
  rw [readings,h,null]

theorem Frame.is_nonzero (h : Frame g E) (k : Label n) : directions E k ≠ 0 := by
  obtain ⟨F,hF,_⟩ := h.inverse
  intro e
  have w := congrArg (fun v => F *ᵥ v) e
  simp only [directions,mulVec_mulVec,hF,one_mulVec,mulVec_zero] at w
  exact nonzero k w

theorem Frame.kernel (h : Frame g E) {T : Form n} (hs : T.IsSymm) :
    sample (directions E) T = 0 ↔ ∃ b : ℝ, T = b • g := by
  have he : (Eᵀ * T * E).IsSymm := by
    rw [IsSymm,transpose_mul,transpose_mul,transpose_transpose,hs.eq,Matrix.mul_assoc]
  rw [readings,vanishing he]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,h.cancel ?_⟩
    dsimp only
    rw [hb,Matrix.mul_smul,Matrix.smul_mul,h]
  · rintro ⟨b,rfl⟩
    exact ⟨b,by rw [Matrix.mul_smul,Matrix.smul_mul,h]⟩

/-- The finite set in any one frame is as strong as every null vector
in every frame. In particular this does not select a preferred basis. -/
theorem Frame.all_null (h : Frame g E) {T : Form n} (hs : T.IsSymm) :
    sample (directions E) T = 0 ↔
      ∀ v : Vec n, v ⬝ᵥ (g *ᵥ v) = 0 → v ⬝ᵥ (T *ᵥ v) = 0 := by
  constructor
  · intro e
    obtain ⟨b,rfl⟩ := (h.kernel hs).mp e
    intro v hv
    rw [smul_mulVec,dotProduct_smul,hv,smul_zero]
  · intro e
    exact funext fun k => e _ (congrFun h.is_null k)

end
end Theory.EinsteinGeometry.Null
