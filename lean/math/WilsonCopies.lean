import math.WilsonWeave

/-!
# Noisy letters in a tensor factor

A slot is a unital star homomorphism J from the N × N matrices to the I × I matrices, for example
A ↦ A ⊗ 1. For every B there is a C with ‖J(A) B‖ = ‖A C‖ for all A (`slot_norm`). So Gaussian
noise in A changes J(A) B at most as much as it changes A C (`slot_kick`), and the size of I does
not matter.

Let every letter i of a word have its own slot J i, and let the matrices x i get independent noise.
Then the bounds of `math.WilsonMiddle` for two words with the same noise hold with the same
constants (`middle_slots`).
-/

set_option autoImplicit false

namespace Theory.WilsonCopies
open scoped Matrix
noncomputable section

/-- A unital star homomorphism between algebras of matrices. -/
abbrev Slot (N I : Type) [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] : Type :=
  Matrix N N ℂ →⋆ₐ[ℂ] Matrix I I ℂ

section
open scoped MatrixOrder ComplexOrder
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

/-- The positive functional A ↦ tr B* J(A) B. -/
def load (J : Slot N I) (B : Matrix I I ℂ) : Matrix N N ℂ →ₗ[ℂ] ℂ where
  toFun Y := (Bᴴ * J Y * B).trace
  map_add' X Y := by rw [map_add,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  map_smul' c X := by
    rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]
    rfl

theorem load_square (J : Slot N I) (B : Matrix I I ℂ) (A : Matrix N N ℂ) :
    load J B (Aᴴ * A) = ((J A * B)ᴴ * (J A * B)).trace := by
  have s : J Aᴴ = (J A)ᴴ := map_star J A
  change (Bᴴ * J (Aᴴ * A) * B).trace = _
  rw [map_mul,s,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem posSemidef_root {D : Matrix N N ℂ} (h : D.PosSemidef) : ∃ C : Matrix N N ℂ, D = C * Cᴴ := by
  obtain ⟨B,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨Bᴴ,by rw [Matrix.conjTranspose_conjTranspose]; exact e⟩

theorem load_nonneg (J : Slot N I) (B : Matrix I I ℂ) {Y : Matrix N N ℂ} (h : Y.PosSemidef) :
    0 ≤ load J B Y := by
  obtain ⟨C,rfl⟩ := posSemidef_root h
  have e := load_square J B Cᴴ
  rw [Matrix.conjTranspose_conjTranspose] at e
  rw [e]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- The functional is given by a positive matrix. -/
theorem slot_square (J : Slot N I) (B : Matrix I I ℂ) : ∃ C : Matrix N N ℂ, ∀ A : Matrix N N ℂ,
    ((J A * B)ᴴ * (J A * B)).trace = ((A * C)ᴴ * (A * C)).trace := by
  let D : Matrix N N ℂ := Matrix.of fun i j => load J B (Matrix.single j i 1)
  have hD (Y : Matrix N N ℂ) : (D * Y).trace = load J B Y := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
    rw [map_sum,Finset.sum_congr rfl fun i _ => map_sum (load J B) _ _,Finset.sum_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : Matrix.single j i (Y j i) = Y j i • Matrix.single j i (1:ℂ) := by simp
    rw [e,map_smul,smul_eq_mul,mul_comm]
    rfl
  have star_load (Y : Matrix N N ℂ) : load J B Yᴴ = star (load J B Y) := by
    have s : J Yᴴ = (J Y)ᴴ := map_star J Y
    change (Bᴴ * J Yᴴ * B).trace = star (Bᴴ * J Y * B).trace
    rw [s,← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have p : D.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      change star (load J B (Matrix.single i j 1)) = load J B (Matrix.single j i 1)
      rw [← star_load,Matrix.conjTranspose_single,star_one]
    have e : star x ⬝ᵥ D *ᵥ x = (D * Matrix.vecMulVec x (star x)).trace := by
      rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
    rw [e,hD]
    exact load_nonneg J B (Matrix.posSemidef_vecMulVec_self_star x)
  obtain ⟨C,hC⟩ := posSemidef_root p
  refine ⟨C,fun A => ?_⟩
  rw [← load_square,← hD,hC,Matrix.conjTranspose_mul]
  rw [Matrix.trace_mul_comm (Cᴴ * Aᴴ),Matrix.mul_assoc C,Matrix.trace_mul_comm C]
  rw [Matrix.trace_mul_comm (A * C)]
  simp only [Matrix.mul_assoc]

end

open Filter Topology MeasureTheory Real Theory.WilsonTransfer Theory.WilsonFrobenius
open Theory.WilsonCloud Theory.WilsonWords Theory.WilsonLoom Theory.WilsonRail
open scoped InnerProductSpace Matrix.Norms.Frobenius

section
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

/-- **A slot times a matrix has the norm of a product of N × N matrices.** -/
theorem slot_norm (J : Slot N I) (B : Matrix I I ℂ) :
    ∃ C : Matrix N N ℂ, ∀ A : Matrix N N ℂ, ‖J A * B‖ = ‖A * C‖ := by
  obtain ⟨C,h⟩ := slot_square J B
  refine ⟨C,fun A => ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,inner_def,inner_def,h A]

theorem slot_orient (J : Slot N I) (b : Bool) (A : Matrix N N ℂ) :
    J (orient b A) = orient b (J A) := by
  cases b
  · exact map_star J A
  rfl

theorem slot_bound (J : Slot N I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A, ‖J A‖ ≤ C * ‖A‖ := by
  obtain ⟨C,h⟩ := slot_norm J 1
  refine ⟨‖C‖,norm_nonneg _,fun A => ?_⟩
  have e := h A
  rw [Matrix.mul_one] at e
  rw [e,mul_comm]
  exact norm_mul_le _ _

theorem slot_cont (J : Slot N I) : Continuous J :=
  LinearMap.continuous_of_finiteDimensional (J.toAlgHom.toLinearMap.restrictScalars ℝ)

variable {β : ℝ}

/-- One noisy letter increases the mean square norm by at most the factor 1 + 2N/β. -/
theorem slot_kick (hb : 0 < β) (J : Slot N I) (b : Bool) {U : Matrix N N ℂ} {B : Matrix I I ℂ}
    (h : ‖orient b (J U) * B‖ = ‖B‖) :
    ∫ z, ‖orient b (J (U + z)) * B‖^2 ∂cloud (Matrix N N ℂ) β ≤
      (1 + 2*Fintype.card N/β) * ‖B‖^2 := by
  obtain ⟨C,hC⟩ := slot_norm J B
  have e (A : Matrix N N ℂ) : ‖orient b (J A) * B‖ = ‖orient b A * C‖ := by
    rw [← slot_orient]
    exact hC _
  have o : ‖C‖ = ‖B‖ := by
    have := hC 1
    rwa [map_one,Matrix.one_mul,Matrix.one_mul,eq_comm] at this
  rw [e,← o] at h
  simp only [e]
  rw [← o]
  exact (kick hb b h).2

end

/-! ## Words -/

section
variable {ι N I F : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] (J : ι → Slot N I)

/-- The letters in their slots. -/
def slots (x : ι → Matrix N N ℂ) : ι → Matrix I I ℂ := fun i => J i (x i)

theorem slots_cont : Continuous (slots J) :=
  continuous_pi fun i => (slot_cont (J i)).comp (continuous_apply i)

theorem slots_update [DecidableEq ι] (x : ι → Matrix N N ℂ) (i : ι) (z : Matrix N N ℂ) :
    slots J (Function.update x i z) = Function.update (slots J x) i (J i z) := by
  funext j
  by_cases k : j = i
  · subst k; simp [slots]
  simp [slots,Function.update_of_ne k]

theorem slots_line [DecidableEq ι] {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (i : ι)
    (u x : ι → Matrix N N ℂ) : ∃ (c : Matrix I I ℂ) (L : Matrix N N ℂ →ₗ[ℝ] Matrix I I ℂ),
      ∀ z, word l (slots J (u + Function.update x i z)) = c + L z := by
  obtain ⟨c,L,e⟩ := word_affine h i (slots J (u + x))
  refine ⟨c + L (J i (u i)),L.comp ((J i).toAlgHom.toLinearMap.restrictScalars ℝ),fun z => ?_⟩
  have s : u + Function.update x i z = Function.update (u + x) i (u i + z) := by
    funext j
    by_cases k : j = i
    · subst k; simp
    simp [Function.update_of_ne k]
  rw [s,slots_update,e,map_add,map_add,add_assoc]
  rfl

theorem slots_still [DecidableEq ι] {l : List (ι × Bool)} {i : ι} (h : i ∉ names l)
    (u x : ι → Matrix N N ℂ) (z : Matrix N N ℂ) :
    word l (slots J (u + Function.update x i z)) = word l (slots J (u + x)) := by
  refine word_congr fun j hj => ?_
  have n : j ≠ i := fun q => h (by rw [names,List.mem_toFinset,← q]; exact hj)
  simp [slots,Function.update_of_ne n]

variable [Fintype ι] {β : ℝ}

theorem mild_slots {f : (ι → Matrix I I ℂ) → F} (h : Mild f) : Mild fun x => f (slots J x) := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  choose D D0 hD using fun i => slot_bound (J i)
  have S0 : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => D0 i
  refine ⟨c.comp (slots_cont J),C,a * ∑ i, D i,hC,mul_nonneg ha S0,fun x => (k _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (hD i (x i)).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := D) (fun j _ => D0 j)
    (Finset.mem_univ i)) (norm_nonneg _)

theorem slots_mild (l : List (ι × Bool)) (u : ι → Matrix N N ℂ) :
    Mild fun x : ι → Matrix N N ℂ => word l (slots J (u + x)) :=
  (mild_slots J (word_wild l)).shift u

variable [DecidableEq ι]

/-- The mean square norm of a word with noise in the letters S, times a matrix. -/
theorem slots_energy (hb : 0 < β) {u : ι → Matrix N N ℂ} (hu : Iso (slots J u)) (S : Finset ι)
    {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (B : Matrix I I ℂ) :
    ∫ x, ‖word l (slots J (u + mask S x)) * B‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
      ‖B‖^2 * (1 + 2*Fintype.card N/β)^(names l ∩ S).card := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  have mild (l : List (ι × Bool)) :
      Mild fun x : ι → Matrix N N ℂ => ‖word l (slots J (u + mask S x)) * B‖^2 := by
    have m : Mild fun x : ι → Matrix N N ℂ => word l (slots J (u + mask S x)) * B := by
      obtain ⟨c,C,a,hC,ha,k⟩ := (slots_mild J l u).mask S
      refine ⟨c.mul continuous_const,C * ‖B‖,a,by positivity,ha,fun x => (norm_mul_le _ _).trans ?_⟩
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (k x) (norm_nonneg _)
    simp only [← real_inner_self_eq_norm_sq]
    exact m.inner m
  induction l with
  | nil => simp [word,names]
  | cons a l ih =>
    obtain ⟨i,b⟩ := a
    rw [List.map_cons,List.nodup_cons] at h
    have ni : i ∉ names l := by simpa [names] using h.1
    rw [names_cons]
    by_cases k : i ∈ S
    · rw [Finset.insert_inter_of_mem k,Finset.card_insert_of_notMem (by simp [ni]),
        pow_succ (1 + _),← mul_assoc,mul_comm _ (1 + _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih h.2) (by positivity))
      rw [redraw_mean hb i (mild _),← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => integral_nonneg fun z =>
        sq_nonneg _) (((mild l).int hb).const_mul _) (Eventually.of_forall fun x => ?_)
      have e (z : Matrix N N ℂ) :
          word ((i,b)::l) (slots J (u + mask S (Function.update x i z))) * B =
            orient b (J i (u i + z)) * (word l (slots J (u + mask S x)) * B) := by
        rw [word,Matrix.mul_assoc]
        congr 1
        · simp [slots,mask,k]
        refine congrArg (· * B) (word_congr fun j hj => ?_)
        have n : j ≠ i := fun q => h.1 (q ▸ hj)
        simp [slots,mask,Function.update_of_ne n]
      simp only [e]
      exact slot_kick hb (J i) b (hu i b _)
    rw [Finset.insert_inter_of_notMem k]
    refine le_trans (integral_congr_ae (Eventually.of_forall fun x => ?_)).le (ih h.2)
    have e : slots J (u + mask S x) i = slots J u i := by simp [slots,mask,k]
    rw [word,e,Matrix.mul_assoc,hu]

omit [Fintype ι] in
theorem slots_left {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (i : ι)
    (u : ι → Matrix N N ℂ) (C : Matrix I I ℂ) :
    Affine i fun x : ι → Matrix N N ℂ => ⟪word l (slots J (u + x)),C⟫_ℝ := by
  intro x
  obtain ⟨c,L,e⟩ := slots_line J h i u x
  refine ⟨⟪c,C⟫_ℝ,{ toFun := fun z => ⟪L z,C⟫_ℝ
                    map_add' := fun y z => by rw [map_add,inner_add_left]
                    map_smul' := fun r z => by rw [map_smul,real_inner_smul_left]; rfl },
    fun z => ?_⟩
  dsimp only
  rw [e,inner_add_left]
  rfl

/-- The mean of a word with noise is the word without noise. -/
theorem slots_mean (hb : 0 < β) {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup)
    (S : Finset ι) (u : ι → Matrix N N ℂ) (C : Matrix I I ℂ) :
    ∫ x, ⟪word l (slots J (u + mask S x)),C⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β =
      ⟪word l (slots J u),C⟫_ℝ := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  have m := (slots_mild J l u).inner (Mild.const C)
  rw [← drop_all hb S m fun i _ => slots_left J h i u C,
    drop_all hb ∅ m fun i _ => slots_left J h i u C]
  simp only [mask_empty,add_zero]
  simp

theorem slots_mean' (hb : 0 < β) {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup)
    (S : Finset ι) (u : ι → Matrix N N ℂ) (B C : Matrix I I ℂ) :
    ∫ x, ⟪word l (slots J (u + mask S x)) * B,C⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β =
      ⟪word l (slots J u) * B,C⟫_ℝ := by
  simp only [Theory.WilsonFrobenius.inner_mul_right]
  exact slots_mean J hb h S u _

omit [DecidableEq ι] [DecidableEq N] in
theorem slots_right {f : (ι → Matrix N N ℂ) → Matrix I I ℂ} (h : Mild f) (B : Matrix I I ℂ) :
    Mild fun x => f x * B := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨c.mul continuous_const,C * ‖B‖,a,by positivity,ha,fun x => (norm_mul_le _ _).trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (k x) (norm_nonneg _)

omit [DecidableEq ι] [DecidableEq N] in
theorem slots_before {f : (ι → Matrix N N ℂ) → Matrix I I ℂ} (h : Mild f) (B : Matrix I I ℂ) :
    Mild fun x => B * f x := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨continuous_const.mul c,‖B‖ * C,a,by positivity,ha,fun x => (norm_mul_le _ _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (k x) (norm_nonneg _)

omit [DecidableEq ι] [DecidableEq N] in
theorem slots_sub {f : (ι → Matrix N N ℂ) → Matrix I I ℂ} (h : Mild f) (B : Matrix I I ℂ) :
    Mild fun x => f x - B := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨c.sub continuous_const,C + ‖B‖,a,by positivity,ha,fun x => (norm_sub_le _ _).trans ?_⟩
  have o : 1 ≤ Real.exp (a * ∑ i, ‖x i‖) := Real.one_le_exp (by positivity)
  nlinarith only [k x,o,norm_nonneg B]

/-- The variance of a noisy word times a matrix. -/
theorem slots_var (hb : 0 < β) {u : ι → Matrix N N ℂ} (hu : Iso (slots J u)) (S : Finset ι)
    {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (s : names l ∩ S = S) (B : Matrix I I ℂ) :
    ∫ x, ‖word l (slots J (u + mask S x)) * B - word l (slots J u) * B‖^2
      ∂cloudy ι (Matrix N N ℂ) β ≤ ((1 + 2*Fintype.card N/β)^S.card - 1) * ‖B‖^2 := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  have m : Mild fun x : ι → Matrix N N ℂ => word l (slots J (u + mask S x)) * B :=
    slots_right ((slots_mild J l u).mask S) B
  have i1 : Integrable (fun x => ‖word l (slots J (u + mask S x)) * B‖^2)
      (cloudy ι (Matrix N N ℂ) β) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact (m.inner m).int hb
  have i2 := ((m.inner (Mild.const (word l (slots J u) * B))).int hb).const_mul 2
  have i3 : Integrable (fun x => ‖word l (slots J (u + mask S x)) * B‖^2 -
      2 * ⟪word l (slots J (u + mask S x)) * B,word l (slots J u) * B⟫_ℝ)
        (cloudy ι (Matrix N N ℂ) β) := i1.sub i2
  simp only [norm_sub_sq_real]
  rw [integral_add i3 (integrable_const _),integral_sub i1 i2,integral_const_mul,
    slots_mean' J hb h,integral_const,probReal_univ,one_smul,real_inner_self_eq_norm_sq,iso_mul hu]
  have q := slots_energy J hb hu S h B
  rw [s] at q
  linarith only [q]

/-- **Two words with the same noise around a matrix.** -/
theorem middle_slots (hb : 0 < β) {u v : ι → Matrix N N ℂ} (hu : Iso (slots J u))
    (hv : Iso (slots J v)) {l l' : List (ι × Bool)} (h : (l.map Prod.fst).Nodup)
    (h' : (l'.map Prod.fst).Nodup) (B C : Matrix I I ℂ) :
    |∫ x, ⟪C,word l (slots J (u + x)) * B * (word l' (slots J (v + x)))ᴴ⟫_ℝ
        ∂cloudy ι (Matrix N N ℂ) β -
      ⟪C,word l (slots J u) * B * (word l' (slots J v))ᴴ⟫_ℝ| ≤
        ((1 + 2*Fintype.card N/β)^(common l l').card - 1) * ((‖B‖^2 + ‖C‖^2)/2) := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  let S := common l l'
  let f (x : ι → Matrix N N ℂ) := word l (slots J (u + mask S x)) * B
  let g (x : ι → Matrix N N ℂ) := C * word l' (slots J (v + mask S x))
  let f0 := word l (slots J u) * B
  let g0 := C * word l' (slots J v)
  have mf : Mild f := slots_right ((slots_mild J l u).mask S) B
  have mg : Mild g := slots_before ((slots_mild J l' v).mask S) C
  have p (W W' : Matrix I I ℂ) : ⟪C,W * B * W'ᴴ⟫_ℝ = ⟪C * W',W * B⟫_ℝ :=
    (Theory.WilsonFrobenius.inner_mul_right W' C (W * B)).symm
  have r (W W' : Matrix I I ℂ) : ⟪C * W',W * B⟫_ℝ = ⟪W',Cᴴ * (W * B)⟫_ℝ :=
    Theory.WilsonFrobenius.inner_mul_left C W' (W * B)
  have r' (W W' : Matrix I I ℂ) : ⟪C * W',W * B⟫_ℝ = ⟪W,C * W' * Bᴴ⟫_ℝ := by
    rw [real_inner_comm,Theory.WilsonFrobenius.inner_mul_right]
  have a : ∫ x, ⟪C,word l (slots J (u + x)) * B * (word l' (slots J (v + x)))ᴴ⟫_ℝ
      ∂cloudy ι (Matrix N N ℂ) β = ∫ x, ⟪g x,f x⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β := by
    simp only [p]
    refine drop_all hb S ((slots_before (slots_mild J l' v) C).inner
      (slots_right (slots_mild J l u) B)) fun i hi x => ?_
    by_cases k : i ∈ names l
    · have k' : i ∉ names l' := fun q => hi (Finset.mem_inter.mpr ⟨k,q⟩)
      simp only [slots_still J k',r']
      exact slots_left J h i u _ x
    simp only [slots_still J k,r]
    exact slots_left J h' i v _ x
  have E1 : ∫ x, ‖f x - f0‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
      ((1 + 2*Fintype.card N/β)^S.card - 1) * ‖B‖^2 :=
    slots_var J hb hu S h (by simp [S,common]) B
  have nb : names (back l') = names l' := by
    rw [names,names,back_names,List.toFinset_reverse]
  have E2 : ∫ x, ‖g x - g0‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
      ((1 + 2*Fintype.card N/β)^S.card - 1) * ‖C‖^2 := by
    have q := slots_var J hb hv S (l := back l')
      (by rw [back_names,List.nodup_reverse]; exact h')
      (by rw [nb,Finset.inter_comm]; simp [S,common,Finset.inter_assoc]) Cᴴ
    rw [Matrix.frobenius_norm_conjTranspose] at q
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) q
    dsimp only
    rw [word_back,word_back,← Matrix.conjTranspose_mul,← Matrix.conjTranspose_mul,
      ← Matrix.conjTranspose_sub,Matrix.frobenius_norm_conjTranspose]
  have mfs : Mild fun x => f x - f0 := slots_sub mf f0
  have mgs : Mild fun x => g x - g0 := slots_sub mg g0
  have i1 : Integrable (fun x => ‖f x - f0‖^2) (cloudy ι (Matrix N N ℂ) β) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact (mfs.inner mfs).int hb
  have i2 : Integrable (fun x => ‖g x - g0‖^2) (cloudy ι (Matrix N N ℂ) β) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact (mgs.inner mgs).int hb
  have j0 := (mg.inner mf).int hb
  have j1 := (mg.inner (Mild.const f0)).int hb
  have j2 := (mf.inner (Mild.const g0)).int hb
  have w1 : ∫ x, ⟪f x,g0⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β = ⟪f0,g0⟫_ℝ := slots_mean' J hb h S u B g0
  have w2 : ∫ x, ⟪g x,f0⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β = ⟪g0,f0⟫_ℝ := by
    simp only [g,g0,f0,r]
    exact slots_mean J hb h' S v _
  have key : ∫ x, ⟪g x - g0,f x - f0⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β =
      ∫ x, ⟪g x,f x⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β - ⟪g0,f0⟫_ℝ := by
    have e (x : ι → Matrix N N ℂ) : ⟪g x - g0,f x - f0⟫_ℝ =
        ⟪g x,f x⟫_ℝ - ⟪g x,f0⟫_ℝ - (⟪f x,g0⟫_ℝ - ⟪g0,f0⟫_ℝ) := by
      rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (f x) g0]
    simp only [e]
    have t1 : Integrable (fun x => ⟪g x,f x⟫_ℝ - ⟪g x,f0⟫_ℝ) (cloudy ι (Matrix N N ℂ) β) :=
      j0.sub j1
    have t2 : Integrable (fun x => ⟪f x,g0⟫_ℝ - ⟪g0,f0⟫_ℝ) (cloudy ι (Matrix N N ℂ) β) :=
      j2.sub (integrable_const _)
    rw [integral_sub t1 t2,integral_sub j0 j1,integral_sub j2 (integrable_const _),w1,w2,
      integral_const,probReal_univ,one_smul,real_inner_comm f0 g0]
    ring
  rw [a,p,← key,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have u (x : ι → Matrix N N ℂ) : ‖⟪g x - g0,f x - f0⟫_ℝ‖ ≤
      1/2 * ‖f x - f0‖^2 + 1/2 * ‖g x - g0‖^2 := by
    have q := norm_inner_le_norm (𝕜 := ℝ) (g x - g0) (f x - f0)
    nlinarith only [q,sq_nonneg (‖g x - g0‖ - ‖f x - f0‖)]
  refine (integral_mono ((mgs.inner mfs).int hb).norm ((i1.const_mul _).add (i2.const_mul _))
    u).trans ?_
  have t : ∫ x, (1/2 * ‖f x - f0‖^2 + 1/2 * ‖g x - g0‖^2) ∂cloudy ι (Matrix N N ℂ) β = _ :=
    integral_add (i1.const_mul _) (i2.const_mul _)
  refine t.le.trans ?_
  rw [integral_const_mul,integral_const_mul]
  change _ ≤ ((1 + 2*Fintype.card N/β)^S.card - 1) * _
  linarith only [E1,E2]

end

end
end Theory.WilsonCopies
