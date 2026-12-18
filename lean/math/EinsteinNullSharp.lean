import math.EinsteinNull

/-!
# Optimality and interpolation of the null tests

Set the 00 entry to zero as a representative modulo the metric.
Every list of values on the chosen rays occurs exactly once in this
slice. No smaller family of scalar linear tests separates the classes.
-/
namespace Theory.EinsteinGeometry.Null
noncomputable section
open Matrix

variable {n : ℕ}

def spatial (i j : Fin n) : Label n :=
  if h : i < j then .inr (.inr ⟨(i,j),h⟩)
  else if h : j < i then .inr (.inr ⟨(j,i),h⟩) else .inr (.inl i)

theorem swap (i j : Fin n) : spatial i j = spatial j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [spatial,h,h.not_gt]
  · rfl
  · simp [spatial,h,h.not_gt]

def entry (i j : Fin (n+1)) : Option (Label n) :=
  Fin.cases (Fin.cases none (fun k => some (.inl k)) j)
    (fun k => Fin.cases (some (.inl k)) (fun l => some (spatial k l)) j) i

def slice : (Label n → ℝ) →ₗ[ℝ] Form n where
  toFun x := Matrix.of fun i j => (entry i j).elim 0 x
  map_add' x y := by
    ext i j
    simp only [of_apply,Matrix.add_apply]
    cases entry i j <;> simp
  map_smul' a x := by
    ext i j
    simp only [RingHom.id_apply,of_apply,Matrix.smul_apply]
    cases entry i j <;> simp

theorem slice_symm (x : Label n → ℝ) : (slice x).IsSymm := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> try rfl
  simp [slice,entry,swap]

theorem slice_zero (x : Label n → ℝ) : slice x 0 0 = 0 := rfl

theorem slice_injective : Function.Injective (slice (n := n)) := by
  intro x y e
  funext k
  rcases k with i | i | ⟨⟨i,j⟩,h⟩
  · exact congrArg (fun T => T 0 i.succ) e
  · have d := congrArg (fun T => T i.succ i.succ) e
    simpa [slice,entry,spatial] using d
  · have d := congrArg (fun T => T i.succ j.succ) e
    simpa [slice,entry,spatial,h] using d

def Separates {ι : Type*} (L : Form n →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ T, T.IsSymm → L T = 0 → ∃ b : ℝ, T = b • metric n

theorem separates : Separates (sample (ray (n := n))) :=
  fun _ h => (vanishing h).mp

theorem Separates.injective {ι : Type*} {L : Form n →ₗ[ℝ] (ι → ℝ)} (h : Separates L) :
    Function.Injective (L.comp slice) := by
  intro x y e
  have d : L (slice (x-y)) = 0 := by rw [map_sub,map_sub]; exact sub_eq_zero.mpr e
  obtain ⟨b,hb⟩ := h _ (slice_symm _) d
  have h0 : b = 0 := by
    have q := congrArg (fun T => T 0 0) hb
    simpa [slice_zero,metric] using q
  apply slice_injective
  rw [h0,zero_smul,map_sub,sub_eq_zero] at hb
  exact hb

theorem lower_bound {ι : Type*} [Fintype ι] {L : Form n →ₗ[ℝ] (ι → ℝ)} (h : Separates L) :
    Fintype.card (Label n) ≤ Fintype.card ι := by
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective h.injective

theorem nine_required {ι : Type*} [Fintype ι] {L : Form 3 →ₗ[ℝ] (ι → ℝ)} (h : Separates L) :
    9 ≤ Fintype.card ι :=
  nine ▸ lower_bound h

theorem interpolate (r : Label n → ℝ) :
    ∃! T : Form n, T.IsSymm ∧ T 0 0 = 0 ∧ sample ray T = r := by
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective separates.injective r
  change sample ray (slice x) = r at hx
  refine ⟨slice x,⟨slice_symm _,slice_zero _,hx⟩,?_⟩
  rintro T ⟨hs,h0,ht⟩
  have w := (kernel (hs.sub (slice_symm x))).mp (by rw [map_sub,hx,ht,sub_self])
  rwa [Matrix.sub_apply,h0,slice_zero,sub_zero,neg_zero,zero_smul,sub_eq_zero] at w

/-- In particular, no ray can be discarded, even among these
explicitly chosen directions. -/
theorem independent (k : Label n) :
    ∃ T : Form n, T.IsSymm ∧ T 0 0 = 0 ∧ sample ray T = Pi.single k 1 :=
  (interpolate _).exists

end
end Theory.EinsteinGeometry.Null
