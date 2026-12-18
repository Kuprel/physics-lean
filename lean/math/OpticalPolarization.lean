import math.OpticalIntensity

/-!
# Unit polarization transported in the transverse quotient
-/
namespace Theory.FieldOptics
noncomputable section
open Matrix Curvature Maxwell OpticalPhase MaxwellOptics
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
  (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
  (g q : Matrix (Fin n) (Fin n) A)

def ParallelMod (k e : Fin n → A) := ∃ w : A, ∀ d, along δ Γ q k e d = w * k d

variable {k a b e : Fin n → A} {I R z : A}

theorem scale_rate (law : covDiv δ Γ q (I • k) = 0) (norm : R * R * I = 1) :
    2 * rate δ q k R = R * covDiv δ Γ q k := by
  have h : rate δ q k (R * R * I) = 0 := by rw [norm]; simp [rate,pair,grad]
  rw [rate_mul,rate_mul] at h
  rw [div_scaled] at law
  linear_combination R * h - R ^ 3 * law +
    (R * covDiv δ Γ q k - 2 * rate δ q k R) * norm

theorem parallel_scale (law : covDiv δ Γ q (intensity q a • k) = 0)
    (t : ∀ d, transport δ Γ q k a d = z * k d) (norm : R * R * intensity q a = 1) :
    ParallelMod δ Γ q k (R • a) := by
  have h := scale_rate δ Γ q law norm
  let y := algebraMap ℝ A (2⁻¹)
  have hy : 2*y = 1 := by
    simpa only [y,map_mul,map_ofNat,map_one] using congrArg (algebraMap ℝ A) (show (2:ℝ)*2⁻¹ = 1 by norm_num)
  refine ⟨y * R * z,fun d => ?_⟩
  rw [along_scale]
  have v := t d
  rw [transport] at v
  linear_combination y * a d * h + y * R * v -
    (rate δ q k R * a d + R * along δ Γ q k a d) * hy

theorem parallel_gauge (h : ParallelMod δ Γ q k e)
    (ray : ∀ d, along δ Γ q k k d = 0) (v : A) :
    ParallelMod δ Γ q k (e + v • k) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w + rate δ q k v,fun d => by
    rw [along_add,along_scale,ray,hw,mul_zero,add_zero,add_mul]⟩

omit [Algebra ℝ A] in
theorem normalized (hs : qᵀ = q) (ha : pair q k a = 0)
    (norm : R * R * intensity q a = 1) :
    pair q k (R • a) = 0 ∧ pair q (R • a) (R • a) = -1 := by
  rw [pair_scale,ha,mul_zero,pair_scale,swap q hs _ a,pair_scale]
  rw [intensity] at norm
  exact ⟨rfl,by linear_combination -norm⟩

end
end Theory.FieldOptics
