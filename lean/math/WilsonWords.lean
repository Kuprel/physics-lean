import math.WilsonCloud

/-!
# Ordered products of matrices with Gaussian noise

A word is a list of letters (i,b). Its value at m is the ordered product of the matrices m i,
where b = false stands for the adjoint. Words that use no index twice are affine in every matrix.

Let every matrix get independent Gaussian noise with density proportional to exp(-b‖z‖²/2). At
matrices which act as isometries (`Iso`) two such words l and l' satisfy

  E ⟪l(u+ω),l'(v+ω)⟫ ≤ ⟪l(u),l'(v)⟫ + N ((1 + 2N/b)^k - 1),

where k is the number of common indices (`pair_noise`). Noise in the other indices drops out. For
the common ones the Cauchy–Schwarz inequality reduces the bound to the second moment of one word,
which is an integral over one matrix at a time (`energy`).

With `math.WilsonHarmonic` this bounds the one-step change of a mean of words (`mix_step`).
-/

set_option autoImplicit false

namespace Theory.WilsonWords
open Filter Topology MeasureTheory Real Theory.WilsonTransfer Theory.WilsonHarmonic
  Theory.WilsonCloud Theory.WilsonFrobenius Theory.WilsonGaussian
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-- The Borel sets for the Frobenius norm. -/
scoped instance matrixMeasurable {N : Type} [Fintype N] : MeasurableSpace (Matrix N N ℂ) :=
  @borel _ Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

scoped instance matrixBorel {N : Type} [Fintype N] : @BorelSpace (Matrix N N ℂ)
    Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    matrixMeasurable := @BorelSpace.mk _ _ _ rfl

/-- The same for the topology of the entries. -/
scoped instance matrixBorel' {N : Type} [Fintype N] : BorelSpace (Matrix N N ℂ) :=
  @BorelSpace.mk _ _ _ rfl

theorem mass_pos {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {b : ℝ} (hb : 0 < b) :
    0 < mass V b := integral_exp_pos (gauss b hb)

theorem space_second (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    SecondCountableTopology V := by
  have := FiniteDimensional.proper ℝ V
  infer_instance

scoped instance matrixSecond {N : Type} [Fintype N] : @SecondCountableTopology (Matrix N N ℂ)
    Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  @space_second (Matrix N N ℂ) Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace _

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- The matrix or its adjoint. -/
def orient (b : Bool) : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ where
  toFun A := if b then A else Aᴴ
  map_add' A B := by cases b <;> simp
  map_smul' r A := by cases b <;> simp [Matrix.conjTranspose_smul]

theorem orient_norm (b : Bool) (A : Matrix N N ℂ) : ‖orient b A‖ = ‖A‖ := by
  cases b
  · exact Matrix.frobenius_norm_conjTranspose A
  rfl

omit [Fintype N] [DecidableEq N] in
theorem orient_cont (b : Bool) : Continuous (orient (N := N) b) := by
  cases b
  · exact continuous_id.matrix_conjTranspose
  exact continuous_id

theorem orient_inner (b : Bool) (A B : Matrix N N ℂ) :
    ⟪A,orient b B⟫_ℝ = ⟪orient b A,B⟫_ℝ := by
  cases b
  · change (Aᴴ * Bᴴ).trace.re = (Aᴴᴴ * B).trace.re
    rw [← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose,Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
    simp
  rfl

/-! ## One noisy factor -/

theorem entry_sq (X : Matrix N N ℂ) : ‖X‖^2 = ∑ i, ∑ j,
    (⟪Matrix.single i j (1:ℂ),X⟫_ℝ^2 + ⟪Matrix.single i j Complex.I,X⟫_ℝ^2) := by
  rw [frobenius_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have a : ⟪Matrix.single i j (1:ℂ),X⟫_ℝ = (X i j).re := by
    simp [inner_def,Matrix.conjTranspose_single,Matrix.trace_single_mul]
  have c : ⟪Matrix.single i j Complex.I,X⟫_ℝ = (X i j).im := by
    simp [inner_def,Matrix.conjTranspose_single,Matrix.trace_single_mul]
  rw [a,c,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem row_sq (i j : N) (c : ℂ) (B : Matrix N N ℂ) :
    ‖Matrix.single i j c * Bᴴ‖^2 = ‖c‖^2 * ∑ k, ‖B k j‖^2 := by
  rw [frobenius_sq,Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.single_mul_apply_same,norm_mul,Matrix.conjTranspose_apply,_root_.norm_star,mul_pow]
  · intro a _ h
    simp [Matrix.single_mul_apply_of_ne (h := h)]
  simp

variable {β : ℝ}

theorem factor_sq (hb : 0 < β) (b : Bool) (B : Matrix N N ℂ) :
    Integrable (fun z => ‖orient b z * B‖^2) (cloud (Matrix N N ℂ) β) ∧
      ∫ z, ‖orient b z * B‖^2 ∂cloud (Matrix N N ℂ) β ≤ 2*Fintype.card N/β * ‖B‖^2 := by
  have e (z : Matrix N N ℂ) : ‖orient b z * B‖^2 = ∑ i, ∑ j,
      (⟪orient b (Matrix.single i j (1:ℂ) * Bᴴ),z⟫_ℝ^2 +
        ⟪orient b (Matrix.single i j Complex.I * Bᴴ),z⟫_ℝ^2) := by
    rw [entry_sq]
    simp only [← orient_inner,inner_mul_right,Matrix.conjTranspose_conjTranspose]
  have q (u : Matrix N N ℂ) := cloud_sq hb u
  have t (i j : N) : Integrable (fun z => ⟪orient b (Matrix.single i j (1:ℂ) * Bᴴ),z⟫_ℝ^2 +
      ⟪orient b (Matrix.single i j Complex.I * Bᴴ),z⟫_ℝ^2) (cloud (Matrix N N ℂ) β) :=
    (q _).add (q _)
  have s (i j : N) : ∫ z, (⟪orient b (Matrix.single i j (1:ℂ) * Bᴴ),z⟫_ℝ^2 +
      ⟪orient b (Matrix.single i j Complex.I * Bᴴ),z⟫_ℝ^2) ∂cloud (Matrix N N ℂ) β ≤
        2/β * ∑ k, ‖B k j‖^2 := by
    rw [integral_add (q _) (q _)]
    refine (add_le_add (cloud_var hb _) (cloud_var hb _)).trans_eq ?_
    rw [orient_norm,orient_norm,row_sq,row_sq,norm_one,Complex.norm_I]
    ring
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t i j,?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t i j]
  refine (Finset.sum_le_sum fun i _ => (integral_finsetSum _ fun j _ => t i j).le.trans
    (Finset.sum_le_sum fun j _ => s i j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_comm,
    ← frobenius_sq]
  ring

/-- One noisy factor increases the mean square norm by at most the factor 1 + 2N/β. -/
theorem kick (hb : 0 < β) (b : Bool) {U B : Matrix N N ℂ} (h : ‖orient b U * B‖ = ‖B‖) :
    Integrable (fun z => ‖orient b (U + z) * B‖^2) (cloud (Matrix N N ℂ) β) ∧
      ∫ z, ‖orient b (U + z) * B‖^2 ∂cloud (Matrix N N ℂ) β ≤
        (1 + 2*Fintype.card N/β) * ‖B‖^2 := by
  have := cloud_prob (V := Matrix N N ℂ) hb
  let L : Matrix N N ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z => 2 * ⟪orient b U * B,orient b z * B⟫_ℝ
      map_add' := fun x y => by rw [map_add,Matrix.add_mul,inner_add_right]; ring
      map_smul' := fun r x => by
        rw [map_smul,Matrix.smul_mul,inner_smul_right]
        simp only [RingHom.id_apply,smul_eq_mul]
        ring }
  have e (z : Matrix N N ℂ) : ‖orient b (U + z) * B‖^2 =
      ‖B‖^2 + L z + ‖orient b z * B‖^2 := by
    rw [map_add,Matrix.add_mul,norm_add_sq_real,h]
    rfl
  obtain ⟨i,s⟩ := factor_sq hb b B
  have l := cloud_linear hb L
  have a : Integrable (fun z => ‖B‖^2 + L z) (cloud (Matrix N N ℂ) β) := (integrable_const _).add l
  simp only [e]
  refine ⟨a.add i,?_⟩
  rw [integral_add a i,integral_add (integrable_const _) l,cloud_zero,integral_const,probReal_univ,
    one_smul]
  linarith only [s]

end

/-! ## Words -/

section
variable {ι : Type} [DecidableEq ι] {N : Type} [Fintype N] [DecidableEq N]

/-- The ordered product along a list of oriented letters. -/
def word : List (ι × Bool) → (ι → Matrix N N ℂ) → Matrix N N ℂ
  | [], _ => 1
  | (i,b)::l, m => orient b (m i) * word l m

/-- The indices of a word. -/
def names (l : List (ι × Bool)) : Finset ι := (l.map Prod.fst).toFinset

theorem names_cons (i : ι) (b : Bool) (l : List (ι × Bool)) :
    names ((i,b)::l) = insert i (names l) := by simp [names]

omit [DecidableEq ι] in
theorem word_congr {l : List (ι × Bool)} {m m' : ι → Matrix N N ℂ}
    (h : ∀ i ∈ l.map Prod.fst, m i = m' i) : word l m = word l m' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,b⟩ := a
    rw [word,word,h i (by simp),ih fun j hj => h j (by simp [hj])]

theorem word_update {l : List (ι × Bool)} {i : ι} (h : i ∉ l.map Prod.fst)
    (m : ι → Matrix N N ℂ) (z : Matrix N N ℂ) : word l (Function.update m i z) = word l m :=
  word_congr fun j hj => Function.update_of_ne (fun e => h (by rw [← e]; exact hj)) _ _

theorem word_affine {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (i : ι)
    (m : ι → Matrix N N ℂ) : ∃ (c : Matrix N N ℂ) (L : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ),
      ∀ z, word l (Function.update m i z) = c + L z := by
  induction l with
  | nil => exact ⟨1,0,fun z => by simp [word]⟩
  | cons a l ih =>
    obtain ⟨j,b⟩ := a
    rw [List.map_cons,List.nodup_cons] at h
    by_cases k : j = i
    · subst k
      refine ⟨0,(LinearMap.mulRight ℝ (word l m)).comp (orient b),fun z => ?_⟩
      rw [word,Function.update_self,word_update h.1,zero_add]
      rfl
    obtain ⟨c,L,e⟩ := ih h.2
    refine ⟨orient b (m j) * c,(LinearMap.mulLeft ℝ (orient b (m j))).comp L,fun z => ?_⟩
    rw [word,Function.update_of_ne k,e,Matrix.mul_add]
    rfl

omit [DecidableEq ι] in
theorem word_cont (l : List (ι × Bool)) : Continuous (word (N := N) l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact ((orient_cont a.2).comp (continuous_apply a.1)).mul ih

omit [DecidableEq ι] in
theorem word_bound (l : List (ι × Bool)) {m : ι → Matrix N N ℂ} {r : ℝ} (h : ∀ i, ‖m i‖ ≤ r) :
    ‖word l m‖ ≤ ‖(1 : Matrix N N ℂ)‖ * exp (l.length * r) := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    refine (norm_mul_le _ _).trans ?_
    rw [orient_norm,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,exp_add,mul_left_comm]
    refine mul_le_mul ?_ ih (norm_nonneg _) (exp_pos _).le
    linarith only [h a.1,add_one_le_exp r]

/-- Every matrix acts as an isometry from the left, and so does its adjoint. -/
def Iso (u : ι → Matrix N N ℂ) : Prop := ∀ i b (B : Matrix N N ℂ), ‖orient b (u i) * B‖ = ‖B‖

omit [DecidableEq ι] in
theorem iso_word {u : ι → Matrix N N ℂ} (h : Iso u) (l : List (ι × Bool)) :
    ‖word l u‖^2 = Fintype.card N := by
  induction l with
  | nil =>
    rw [word,frobenius_sq]
    simp [Matrix.one_apply,apply_ite]
  | cons a l ih => rw [word,h,ih]

variable [Fintype ι] {β : ℝ}

omit [DecidableEq ι] in
theorem word_mild (l : List (ι × Bool)) (u : ι → Matrix N N ℂ) :
    Mild fun x : ι → Matrix N N ℂ => word l (u + x) := by
  refine ⟨(word_cont l).comp (continuous_const.add continuous_id),
    ‖(1 : Matrix N N ℂ)‖ * exp (l.length * ∑ i, ‖u i‖),l.length,by positivity,by positivity,
    fun x => ?_⟩
  rw [mul_assoc,← exp_add,← mul_add]
  refine word_bound l fun i => (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.single_le_sum (f := fun i => ‖u i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  exact Finset.single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- The mean square norm of a word with noise in the indices S. -/
theorem energy (hb : 0 < β) {u : ι → Matrix N N ℂ} (hu : Iso u) (S : Finset ι)
    {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) :
    ∫ x, ‖word l (u + mask S x)‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
      Fintype.card N * (1 + 2*Fintype.card N/β)^(names l ∩ S).card := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  have mild (l : List (ι × Bool)) :
      Mild fun x : ι → Matrix N N ℂ => ‖word l (u + mask S x)‖^2 := by
    simp only [← real_inner_self_eq_norm_sq]
    exact ((word_mild l u).mask S).inner ((word_mild l u).mask S)
  induction l with
  | nil =>
    simp only [word]
    have e : ‖(1 : Matrix N N ℂ)‖^2 = Fintype.card N := iso_word hu []
    simp [names,e]
  | cons a l ih =>
    obtain ⟨i,b⟩ := a
    rw [List.map_cons,List.nodup_cons] at h
    have ni : i ∉ names l := by simpa [names] using h.1
    rw [names_cons]
    by_cases k : i ∈ S
    · rw [Finset.insert_inter_of_mem k,Finset.card_insert_of_notMem (by simp [ni]),pow_succ,
        ← mul_assoc,mul_comm _ (1 + _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih h.2) (by positivity))
      rw [redraw_mean hb i (mild _),← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => integral_nonneg fun z =>
        sq_nonneg _) (((mild l).int hb).const_mul _) (Eventually.of_forall fun x => ?_)
      have e (z : Matrix N N ℂ) : word ((i,b)::l) (u + mask S (Function.update x i z)) =
          orient b (u i + z) * word l (u + mask S x) := by
        rw [word]
        congr 1
        · simp [mask,k]
        refine word_congr fun j hj => ?_
        have n : j ≠ i := fun q => h.1 (q ▸ hj)
        simp [mask,Function.update_of_ne n]
      simp only [e]
      exact (kick hb b (hu i b _)).2
    rw [Finset.insert_inter_of_notMem k]
    refine le_trans (integral_congr_ae (Eventually.of_forall fun x => ?_)).le (ih h.2)
    have e : (u + mask S x) i = u i := by simp [mask,k]
    rw [word,e,hu]

/-- The common indices of two words. -/
def common (l l' : List (ι × Bool)) : Finset ι := names l ∩ names l'

omit [Fintype ι] in
theorem word_line {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (i : ι)
    (u x : ι → Matrix N N ℂ) : ∃ (c : Matrix N N ℂ) (L : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ),
      ∀ z, word l (u + Function.update x i z) = c + L z := by
  obtain ⟨c,L,e⟩ := word_affine h i (u + x)
  refine ⟨c + L (u i),L,fun z => ?_⟩
  have s : u + Function.update x i z = Function.update (u + x) i (u i + z) := by
    funext j
    by_cases k : j = i
    · subst k; simp
    simp [Function.update_of_ne k]
  rw [s,e,map_add,add_assoc]

omit [Fintype ι] in
theorem word_still {l : List (ι × Bool)} {i : ι} (h : i ∉ names l)
    (u x : ι → Matrix N N ℂ) (z : Matrix N N ℂ) :
    word l (u + Function.update x i z) = word l (u + x) := by
  refine word_congr fun j hj => ?_
  have n : j ≠ i := fun q => h (by rw [names,List.mem_toFinset,← q]; exact hj)
  simp [Function.update_of_ne n]

omit [Fintype ι] in
theorem line_left {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (i : ι)
    (u : ι → Matrix N N ℂ) (C : Matrix N N ℂ) :
    Affine i fun x : ι → Matrix N N ℂ => ⟪word l (u + x),C⟫_ℝ := by
  intro x
  obtain ⟨c,L,e⟩ := word_line h i u x
  refine ⟨⟪c,C⟫_ℝ,{ toFun := fun z => ⟪L z,C⟫_ℝ
                    map_add' := fun y z => by rw [map_add,inner_add_left]
                    map_smul' := fun r z => by rw [map_smul,real_inner_smul_left]; rfl },
    fun z => ?_⟩
  dsimp only
  rw [e,inner_add_left]
  rfl

/-- The mean of a word with noise is the word without noise. -/
theorem word_mean (hb : 0 < β) {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup)
    (S : Finset ι) (u : ι → Matrix N N ℂ) (C : Matrix N N ℂ) :
    ∫ x, ⟪word l (u + mask S x),C⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β = ⟪word l u,C⟫_ℝ := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  have m := (word_mild l u).inner (Mild.const C)
  rw [← drop_all hb S m fun i _ => line_left h i u C,drop_all hb ∅ m fun i _ => line_left h i u C]
  simp only [mask_empty,add_zero]
  simp

/-- **Two words with the same noise.** Only the common indices count. -/
theorem pair_noise (hb : 0 < β) {u v : ι → Matrix N N ℂ} (hu : Iso u) (hv : Iso v)
    {l l' : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (h' : (l'.map Prod.fst).Nodup) :
    ∫ x, ⟪word l (u + x),word l' (v + x)⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β ≤
      ⟪word l u,word l' v⟫_ℝ +
        Fintype.card N * ((1 + 2*Fintype.card N/β)^(common l l').card - 1) := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  let S := common l l'
  let f (x : ι → Matrix N N ℂ) := word l (u + mask S x)
  let g (x : ι → Matrix N N ℂ) := word l' (v + mask S x)
  have mf : Mild f := (word_mild l u).mask S
  have mg : Mild g := (word_mild l' v).mask S
  have a : ∫ x, ⟪word l (u + x),word l' (v + x)⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β =
      ∫ x, ⟪f x,g x⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β := by
    refine drop_all hb S ((word_mild l u).inner (word_mild l' v)) fun i hi x => ?_
    by_cases k : i ∈ names l
    · have k' : i ∉ names l' := fun q => hi (Finset.mem_inter.mpr ⟨k,q⟩)
      simp only [word_still k']
      exact line_left h i u _ x
    simp only [word_still k]
    obtain ⟨c,L,e⟩ := line_left h' i v (word l (u + x)) x
    exact ⟨c,L,fun z => by rw [real_inner_comm]; exact e z⟩
  have E {l : List (ι × Bool)} {u : ι → Matrix N N ℂ} (hu : Iso u) (h : (l.map Prod.fst).Nodup)
      (s : names l ∩ S = S) : ∫ x, ‖word l (u + mask S x) - word l u‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
        Fintype.card N * ((1 + 2*Fintype.card N/β)^S.card - 1) := by
    have m : Mild fun x : ι → Matrix N N ℂ => word l (u + mask S x) := (word_mild l u).mask S
    have i1 : Integrable (fun x => ‖word l (u + mask S x)‖^2) (cloudy ι (Matrix N N ℂ) β) := by
      simp only [← real_inner_self_eq_norm_sq]
      exact (m.inner m).int hb
    have i2 := ((m.inner (Mild.const (word l u))).int hb).const_mul 2
    have i3 : Integrable (fun x => ‖word l (u + mask S x)‖^2 -
        2 * ⟪word l (u + mask S x),word l u⟫_ℝ) (cloudy ι (Matrix N N ℂ) β) := i1.sub i2
    simp only [norm_sub_sq_real]
    rw [integral_add i3 (integrable_const _),integral_sub i1 i2,integral_const_mul,word_mean hb h,
      integral_const,probReal_univ,one_smul,real_inner_self_eq_norm_sq,iso_word hu]
    have q := energy hb hu S h
    rw [s] at q
    linarith only [q]
  have b1 := E hu h (by simp [S,common])
  have b2 := E hv h' (by rw [Finset.inter_comm]; simp [S,common,Finset.inter_assoc])
  have p (x : ι → Matrix N N ℂ) : ⟪f x,g x⟫_ℝ ≤
      (1/2 * ‖f x - word l u‖^2 + 1/2 * ‖g x - word l' v‖^2) +
        (⟪f x,word l' v⟫_ℝ + ⟪g x,word l u⟫_ℝ - ⟪word l u,word l' v⟫_ℝ) := by
    have q := norm_sub_sq_real (f x - word l u) (g x - word l' v)
    have r := sq_nonneg ‖f x - word l u - (g x - word l' v)‖
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (g x) (word l u)] at q
    linarith only [q,r]
  have j1 : Integrable (fun x => 1/2 * ‖f x - word l u‖^2) (cloudy ι (Matrix N N ℂ) β) := by
    have m : Mild fun x => f x - word l u := by
      have e : (fun x => f x - word l u) = fun x => word l (u + mask S x) - word l u := rfl
      obtain ⟨c,C,a,hC,ha,k⟩ := mf
      refine ⟨c.sub continuous_const,C + ‖word l u‖,a,by positivity,ha,fun x => ?_⟩
      refine (norm_sub_le _ _).trans ?_
      have o : 1 ≤ exp (a * ∑ i, ‖x i‖) := one_le_exp (by positivity)
      nlinarith only [k x,o,norm_nonneg (word l u)]
    simp only [← real_inner_self_eq_norm_sq]
    exact ((m.inner m).int hb).const_mul _
  have j2 : Integrable (fun x => 1/2 * ‖g x - word l' v‖^2) (cloudy ι (Matrix N N ℂ) β) := by
    have m : Mild fun x => g x - word l' v := by
      obtain ⟨c,C,a,hC,ha,k⟩ := mg
      refine ⟨c.sub continuous_const,C + ‖word l' v‖,a,by positivity,ha,fun x => ?_⟩
      refine (norm_sub_le _ _).trans ?_
      have o : 1 ≤ exp (a * ∑ i, ‖x i‖) := one_le_exp (by positivity)
      nlinarith only [k x,o,norm_nonneg (word l' v)]
    simp only [← real_inner_self_eq_norm_sq]
    exact ((m.inner m).int hb).const_mul _
  have j3 := (mf.inner (Mild.const (word l' v))).int hb
  have j4 := (mg.inner (Mild.const (word l u))).int hb
  have j5 : Integrable (fun x => 1/2 * ‖f x - word l u‖^2 + 1/2 * ‖g x - word l' v‖^2)
      (cloudy ι (Matrix N N ℂ) β) := j1.add j2
  have j6 : Integrable (fun x => ⟪f x,word l' v⟫_ℝ + ⟪g x,word l u⟫_ℝ)
      (cloudy ι (Matrix N N ℂ) β) := j3.add j4
  have j7 : Integrable (fun x => ⟪f x,word l' v⟫_ℝ + ⟪g x,word l u⟫_ℝ - ⟪word l u,word l' v⟫_ℝ)
      (cloudy ι (Matrix N N ℂ) β) := j6.sub (integrable_const _)
  have w1 : ∫ x, ⟪f x,word l' v⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β = _ := word_mean hb h S u _
  have w2 : ∫ x, ⟪g x,word l u⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β = _ := word_mean hb h' S v _
  rw [a]
  refine (integral_mono ((mf.inner mg).int hb) (j5.add j7) p).trans ?_
  have t : ∫ x, ((1/2 * ‖f x - word l u‖^2 + 1/2 * ‖g x - word l' v‖^2) +
      (⟪f x,word l' v⟫_ℝ + ⟪g x,word l u⟫_ℝ - ⟪word l u,word l' v⟫_ℝ))
        ∂cloudy ι (Matrix N N ℂ) β = _ := integral_add j5 j7
  refine t.le.trans ?_
  rw [integral_add j1 j2,integral_sub j6 (integrable_const _),integral_add j3 j4,w1,w2,
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,
    real_inner_comm (word l u)]
  change _ ≤ _ + Fintype.card N * ((1 + 2*Fintype.card N/β)^S.card - 1)
  linarith only [b1,b2]

end

/-! ## Means of words -/

section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : Type} [Fintype N] [DecidableEq N]
  {Γ : Type} [Fintype Γ] {β : ℝ}

/-- A weighted sum of words, on the Hilbert space sum of the matrix spaces. -/
def mix (p : Γ → ℝ) (l : Γ → List (ι × Bool)) (U : PiLp 2 fun _ : ι => Matrix N N ℂ) :
    Matrix N N ℂ := ∑ γ, p γ • word (l γ) (WithLp.ofLp U)

omit [DecidableEq ι] [Fintype ι] in
theorem mix_cont (p : Γ → ℝ) (l : Γ → List (ι × Bool)) : Continuous (mix (N := N) p l) :=
  continuous_finsetSum _ fun γ _ =>
    ((word_cont (l γ)).comp (PiLp.continuous_ofLp 2 _)).const_smul (p γ)

omit [DecidableEq ι] in
theorem mix_tame (p : Γ → ℝ) (l : Γ → List (ι × Bool)) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ Tame C a (mix (N := N) p l) := by
  let n : ℕ := ∑ γ, (l γ).length
  refine ⟨(∑ γ, |p γ|) * ‖(1 : Matrix N N ℂ)‖,n,by positivity,by positivity,fun U => ?_⟩
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((word_bound (l γ) fun i => PiLp.norm_apply_le U i).trans ?_)
    (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _))) (norm_nonneg _)
  exact_mod_cast Finset.single_le_sum (f := fun γ => (l γ).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ γ)

theorem mix_harmonic (hb : 0 < β) (p : Γ → ℝ) {l : Γ → List (ι × Bool)}
    (h : ∀ γ, ((l γ).map Prod.fst).Nodup) : Harmonic β (mix (N := N) p l) := by
  intro U
  obtain ⟨C,a,hC,ha,t⟩ := mix_tame (N := N) p l
  refine ext_inner_left ℝ fun D => ?_
  rw [← integral_inner (shift_int t (mix_cont p l) hC ha hb U)]
  simp only [inner_smul_right]
  rw [cloud_split hb fun m => ⟪D,mix p l (U + m)⟫_ℝ]
  congr 1
  have e (x : ι → Matrix N N ℂ) : ⟪D,mix p l (U + WithLp.toLp 2 x)⟫_ℝ =
      ∑ γ, p γ * ⟪word (l γ) (WithLp.ofLp U + x),D⟫_ℝ := by
    rw [mix,inner_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [real_inner_smul_right,real_inner_comm]
    rfl
  simp only [e]
  rw [integral_finsetSum _ fun γ _ =>
    (((word_mild (l γ) _).inner (Mild.const D)).int hb).const_mul _,mix,inner_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have m := word_mean hb (h γ) Finset.univ (WithLp.ofLp U) D
  simp only [mask_univ] at m
  rw [integral_const_mul,real_inner_smul_right,real_inner_comm,← m]

/-- The mean over pairs of words of the noise factor. -/
def overlap (N : Type) [Fintype N] (β : ℝ) (p : Γ → ℝ) (l : Γ → List (ι × Bool)) : ℝ :=
  ∑ γ, ∑ δ, p γ * p δ * ((1 + 2*Fintype.card N/β)^(common (l γ) (l δ)).card - 1)

omit [Fintype ι] [DecidableEq N] in
theorem overlap_nonneg (hb : 0 < β) {p : Γ → ℝ} (hp : ∀ γ, 0 ≤ p γ) (l : Γ → List (ι × Bool)) :
    0 ≤ overlap N β p l := by
  refine Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun δ _ =>
    mul_nonneg (mul_nonneg (hp γ) (hp δ)) (sub_nonneg.mpr (one_le_pow₀ ?_))
  have : 0 ≤ 2*(Fintype.card N : ℝ)/β := by positivity
  linarith only [this]

theorem mix_noise (hb : 0 < β) {p : Γ → ℝ} (hp : ∀ γ, 0 ≤ p γ) {l : Γ → List (ι × Bool)}
    (h : ∀ γ, ((l γ).map Prod.fst).Nodup) {U V : PiLp 2 fun _ : ι => Matrix N N ℂ}
    (hU : Iso (WithLp.ofLp U)) (hV : Iso (WithLp.ofLp V)) :
    noise β (mix p l) U V - mass (PiLp 2 fun _ : ι => Matrix N N ℂ) β * ⟪mix p l U,mix p l V⟫_ℝ ≤
      mass (PiLp 2 fun _ : ι => Matrix N N ℂ) β * (Fintype.card N * overlap N β p l) := by
  have m0 : 0 ≤ mass (PiLp 2 fun _ : ι => Matrix N N ℂ) β :=
    integral_nonneg fun _ => (exp_pos _).le
  rw [noise,cloud_split hb fun m => ⟪mix p l (U + m),mix p l (V + m)⟫_ℝ,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ m0
  have e (U V : PiLp 2 fun _ : ι => Matrix N N ℂ) : ⟪mix p l U,mix p l V⟫_ℝ = ∑ γ, ∑ δ,
      p γ * p δ * ⟪word (l γ) (WithLp.ofLp U),word (l δ) (WithLp.ofLp V)⟫_ℝ := by
    rw [mix,mix,sum_inner]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]
  have i (γ δ : Γ) := ((((word_mild (l γ) (WithLp.ofLp U)).inner
    (word_mild (l δ) (WithLp.ofLp V))).int hb).const_mul (p γ * p δ))
  simp only [e]
  change ∫ x, ∑ γ, ∑ δ, p γ * p δ * ⟪word (l γ) (WithLp.ofLp U + x),
    word (l δ) (WithLp.ofLp V + x)⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β - _ ≤ _
  rw [integral_finsetSum _ fun γ _ => integrable_finsetSum _ fun δ _ => i γ δ,
    ← Finset.sum_sub_distrib,overlap,Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [integral_finsetSum _ fun δ _ => i γ δ,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun δ _ => ?_
  rw [integral_const_mul]
  have q := mul_le_mul_of_nonneg_left (pair_noise hb hU hV (h γ) (h δ)) (mul_nonneg (hp γ) (hp δ))
  linarith only [q]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] {K : X → X → ℝ} {w : X → ℝ}
  {Φ : X → PiLp 2 fun _ : ι => Matrix N N ℂ}

/-- **The one-step bound for a mean of words.** -/
theorem mix_step (hb : 0 < β) (hw : Continuous w) (pw : ∀ x, 0 ≤ w x) (hK : Squares K)
    (hΦ : Continuous Φ) (iso : ∀ x, Iso (WithLp.ofLp (Φ x))) {p : Γ → ℝ} (hp : ∀ γ, 0 ≤ p γ)
    {l : Γ → List (ι × Bool)} (h : ∀ γ, ((l γ).map Prod.fst).Nodup) :
    ∫ q, weight β w K Φ q * ‖mix p l (Φ q.1) - mix p l (Φ q.2)‖^2 ∂μ.prod μ ≤
      Fintype.card N * overlap N β p l * ∫ q, weight β w K Φ q ∂μ.prod μ := by
  obtain ⟨C,a,hC,ha,t⟩ := mix_tame (N := N) p l
  have s := step μ hb hw hK hΦ (mix_cont p l) t hC ha (mix_harmonic hb p h)
  have m0 : 0 < mass (PiLp 2 fun _ : ι => Matrix N N ℂ) β := mass_pos hb
  have pW := weight_nonneg β pw K Φ
  have cW := weight_cont β hw hK hΦ
  refine le_of_mul_le_mul_left (s.trans ?_) m0
  have r : 0 ≤ mass (PiLp 2 fun _ : ι => Matrix N N ℂ) β * (Fintype.card N * overlap N β p l) :=
    mul_nonneg m0.le (mul_nonneg (by positivity) (overlap_nonneg hb hp l))
  have e : mass (PiLp 2 fun _ : ι => Matrix N N ℂ) β * (Fintype.card N * overlap N β p l *
      ∫ q, weight β w K Φ q ∂μ.prod μ) = ∫ q, weight β w K Φ q *
        (mass (PiLp 2 fun _ : ι => Matrix N N ℂ) β * (Fintype.card N * overlap N β p l))
          ∂μ.prod μ := by
    rw [integral_mul_const]
    ring
  rw [e]
  by_cases i : Integrable (fun q : X × X => weight β w K Φ q *
      (noise β (mix p l) (Φ q.1) (Φ q.2) - mass (PiLp 2 fun _ : ι => Matrix N N ℂ) β *
        ⟪mix p l (Φ q.1),mix p l (Φ q.2)⟫_ℝ)) (μ.prod μ)
  · refine integral_mono i ((compact_int μ cW).mul_const _) fun q => ?_
    exact mul_le_mul_of_nonneg_left (mix_noise hb hp h (iso _) (iso _)) (pW q)
  rw [integral_undef i]
  exact integral_nonneg fun q => mul_nonneg (pW q) r

end

end
end Theory.WilsonWords
