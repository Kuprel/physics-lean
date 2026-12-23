import math.WilsonSandwich
import math.WilsonWords

/-!
# Two noisy words around a matrix

Let two words get the same Gaussian noise. The map B ↦ E l(u+ω) B l'(v+ω)* differs from
B ↦ l(u) B l'(v)* by an operator of norm at most (1 + 2N/β)^k - 1, where k is the number of common
letters (`blur_norm`). This is `Theory.WilsonWords.pair_noise` with a matrix between the words.
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonWords
open Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable {ι : Type} {N : Type} [Fintype N] [DecidableEq N]

theorem word_append (l k : List (ι × Bool)) (m : ι → Matrix N N ℂ) :
    word (l ++ k) m = word l m * word k m := by
  induction l with
  | nil => exact (Matrix.one_mul _).symm
  | cons a l ih => rw [List.cons_append,word,word,ih,Matrix.mul_assoc]

/-- The word of the adjoint. -/
def back (l : List (ι × Bool)) : List (ι × Bool) := (l.map fun a => (a.1,!a.2)).reverse

theorem word_back (l : List (ι × Bool)) (m : ι → Matrix N N ℂ) : word (back l) m = (word l m)ᴴ := by
  induction l with
  | nil => exact Matrix.conjTranspose_one.symm
  | cons a l ih =>
    obtain ⟨i,b⟩ := a
    have e : back ((i,b)::l) = back l ++ [(i,!b)] := by
      rw [back,List.map_cons,List.reverse_cons]
      rfl
    rw [e,word_append,ih,word,word,word,Matrix.conjTranspose_mul,Matrix.mul_one]
    refine congrArg ((word l m)ᴴ * ·) ?_
    cases b
    · exact (Matrix.conjTranspose_conjTranspose _).symm
    rfl

theorem back_names (l : List (ι × Bool)) : (back l).map Prod.fst = (l.map Prod.fst).reverse := by
  rw [back,List.map_reverse,List.map_map]
  rfl

theorem iso_mul {u : ι → Matrix N N ℂ} (h : Iso u) (l : List (ι × Bool)) (B : Matrix N N ℂ) :
    ‖word l u * B‖ = ‖B‖ := by
  induction l with
  | nil => rw [word,Matrix.one_mul]
  | cons a l ih => rw [word,Matrix.mul_assoc,h,ih]

theorem iso_mul' {u : ι → Matrix N N ℂ} (h : Iso u) (l : List (ι × Bool)) (B : Matrix N N ℂ) :
    ‖B * word l u‖ = ‖B‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose,Matrix.conjTranspose_mul,← word_back,iso_mul h,
    Matrix.frobenius_norm_conjTranspose]

variable [Fintype ι] {β : ℝ}

theorem mild_right {f : (ι → Matrix N N ℂ) → Matrix N N ℂ} (h : Mild f) (B : Matrix N N ℂ) :
    Mild fun x => f x * B := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨c.mul continuous_const,C * ‖B‖,a,by positivity,ha,fun x => (norm_mul_le _ _).trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (k x) (norm_nonneg _)

theorem mild_left {f : (ι → Matrix N N ℂ) → Matrix N N ℂ} (h : Mild f) (B : Matrix N N ℂ) :
    Mild fun x => B * f x := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨continuous_const.mul c,‖B‖ * C,a,by positivity,ha,fun x => (norm_mul_le _ _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (k x) (norm_nonneg _)

theorem mild_sub {f : (ι → Matrix N N ℂ) → Matrix N N ℂ} (h : Mild f) (B : Matrix N N ℂ) :
    Mild fun x => f x - B := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨c.sub continuous_const,C + ‖B‖,a,by positivity,ha,fun x => (norm_sub_le _ _).trans ?_⟩
  have o : 1 ≤ Real.exp (a * ∑ i, ‖x i‖) := Real.one_le_exp (by positivity)
  nlinarith only [k x,o,norm_nonneg B]

variable [DecidableEq ι]

/-- The mean square norm of a word with noise in the indices S, times a matrix. -/
theorem energy_mul (hb : 0 < β) {u : ι → Matrix N N ℂ} (hu : Iso u) (S : Finset ι)
    {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (B : Matrix N N ℂ) :
    ∫ x, ‖word l (u + mask S x) * B‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
      ‖B‖^2 * (1 + 2*Fintype.card N/β)^(names l ∩ S).card := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  have mild (l : List (ι × Bool)) :
      Mild fun x : ι → Matrix N N ℂ => ‖word l (u + mask S x) * B‖^2 := by
    simp only [← real_inner_self_eq_norm_sq]
    exact (mild_right ((word_mild l u).mask S) B).inner (mild_right ((word_mild l u).mask S) B)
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
      have e (z : Matrix N N ℂ) : word ((i,b)::l) (u + mask S (Function.update x i z)) * B =
          orient b (u i + z) * (word l (u + mask S x) * B) := by
        rw [word,Matrix.mul_assoc]
        congr 1
        · simp [mask,k]
        refine congrArg (· * B) (word_congr fun j hj => ?_)
        have n : j ≠ i := fun q => h.1 (q ▸ hj)
        simp [mask,Function.update_of_ne n]
      simp only [e]
      exact (kick hb b (hu i b _)).2
    rw [Finset.insert_inter_of_notMem k]
    refine le_trans (integral_congr_ae (Eventually.of_forall fun x => ?_)).le (ih h.2)
    have e : (u + mask S x) i = u i := by simp [mask,k]
    rw [word,e,Matrix.mul_assoc,hu]

theorem word_mean' (hb : 0 < β) {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup)
    (S : Finset ι) (u : ι → Matrix N N ℂ) (B C : Matrix N N ℂ) :
    ∫ x, ⟪word l (u + mask S x) * B,C⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β = ⟪word l u * B,C⟫_ℝ := by
  simp only [Theory.WilsonFrobenius.inner_mul_right]
  exact word_mean hb h S u _

/-- The variance of a noisy word times a matrix. -/
theorem word_var (hb : 0 < β) {u : ι → Matrix N N ℂ} (hu : Iso u) (S : Finset ι)
    {l : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (s : names l ∩ S = S) (B : Matrix N N ℂ) :
    ∫ x, ‖word l (u + mask S x) * B - word l u * B‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
      ((1 + 2*Fintype.card N/β)^S.card - 1) * ‖B‖^2 := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  have m : Mild fun x : ι → Matrix N N ℂ => word l (u + mask S x) * B :=
    mild_right ((word_mild l u).mask S) B
  have i1 : Integrable (fun x => ‖word l (u + mask S x) * B‖^2) (cloudy ι (Matrix N N ℂ) β) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact (m.inner m).int hb
  have i2 := ((m.inner (Mild.const (word l u * B))).int hb).const_mul 2
  have i3 : Integrable (fun x => ‖word l (u + mask S x) * B‖^2 -
      2 * ⟪word l (u + mask S x) * B,word l u * B⟫_ℝ) (cloudy ι (Matrix N N ℂ) β) := i1.sub i2
  simp only [norm_sub_sq_real]
  rw [integral_add i3 (integrable_const _),integral_sub i1 i2,integral_const_mul,word_mean' hb h,
    integral_const,probReal_univ,one_smul,real_inner_self_eq_norm_sq,iso_mul hu]
  have q := energy_mul hb hu S h B
  rw [s] at q
  linarith only [q]

/-- **Two words with the same noise around a matrix.** -/
theorem middle (hb : 0 < β) {u v : ι → Matrix N N ℂ} (hu : Iso u) (hv : Iso v)
    {l l' : List (ι × Bool)} (h : (l.map Prod.fst).Nodup) (h' : (l'.map Prod.fst).Nodup)
    (B C : Matrix N N ℂ) :
    |∫ x, ⟪C,word l (u + x) * B * (word l' (v + x))ᴴ⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β -
      ⟪C,word l u * B * (word l' v)ᴴ⟫_ℝ| ≤
        ((1 + 2*Fintype.card N/β)^(common l l').card - 1) * ((‖B‖^2 + ‖C‖^2)/2) := by
  have hp := cloudy_prob (ι := ι) (V := Matrix N N ℂ) hb
  let S := common l l'
  let f (x : ι → Matrix N N ℂ) := word l (u + mask S x) * B
  let g (x : ι → Matrix N N ℂ) := C * word l' (v + mask S x)
  let f0 := word l u * B
  let g0 := C * word l' v
  have mf : Mild f := mild_right ((word_mild l u).mask S) B
  have mg : Mild g := mild_left ((word_mild l' v).mask S) C
  have p (W W' : Matrix N N ℂ) : ⟪C,W * B * W'ᴴ⟫_ℝ = ⟪C * W',W * B⟫_ℝ :=
    (Theory.WilsonFrobenius.inner_mul_right W' C (W * B)).symm
  have r (W W' : Matrix N N ℂ) : ⟪C * W',W * B⟫_ℝ = ⟪W',Cᴴ * (W * B)⟫_ℝ :=
    Theory.WilsonFrobenius.inner_mul_left C W' (W * B)
  have r' (W W' : Matrix N N ℂ) : ⟪C * W',W * B⟫_ℝ = ⟪W,C * W' * Bᴴ⟫_ℝ := by
    rw [real_inner_comm,Theory.WilsonFrobenius.inner_mul_right]
  have a : ∫ x, ⟪C,word l (u + x) * B * (word l' (v + x))ᴴ⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β =
      ∫ x, ⟪g x,f x⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β := by
    simp only [p]
    refine drop_all hb S ((mild_left (word_mild l' v) C).inner (mild_right (word_mild l u) B))
      fun i hi x => ?_
    by_cases k : i ∈ names l
    · have k' : i ∉ names l' := fun q => hi (Finset.mem_inter.mpr ⟨k,q⟩)
      simp only [word_still k',r']
      exact line_left h i u _ x
    simp only [word_still k,r]
    exact line_left h' i v _ x
  have E1 : ∫ x, ‖f x - f0‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
      ((1 + 2*Fintype.card N/β)^S.card - 1) * ‖B‖^2 :=
    word_var hb hu S h (by simp [S,common]) B
  have nb : names (back l') = names l' := by
    rw [names,names,back_names,List.toFinset_reverse]
  have E2 : ∫ x, ‖g x - g0‖^2 ∂cloudy ι (Matrix N N ℂ) β ≤
      ((1 + 2*Fintype.card N/β)^S.card - 1) * ‖C‖^2 := by
    have q := word_var hb hv S (l := back l') (by rw [back_names,List.nodup_reverse]; exact h')
      (by rw [nb,Finset.inter_comm]; simp [S,common,Finset.inter_assoc]) Cᴴ
    rw [Matrix.frobenius_norm_conjTranspose] at q
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) q
    dsimp only
    rw [word_back,word_back,← Matrix.conjTranspose_mul,← Matrix.conjTranspose_mul,
      ← Matrix.conjTranspose_sub,Matrix.frobenius_norm_conjTranspose]
  have mfs : Mild fun x => f x - f0 := mild_sub mf f0
  have mgs : Mild fun x => g x - g0 := mild_sub mg g0
  have i1 : Integrable (fun x => ‖f x - f0‖^2) (cloudy ι (Matrix N N ℂ) β) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact (mfs.inner mfs).int hb
  have i2 : Integrable (fun x => ‖g x - g0‖^2) (cloudy ι (Matrix N N ℂ) β) := by
    simp only [← real_inner_self_eq_norm_sq]
    exact (mgs.inner mgs).int hb
  have j0 := (mg.inner mf).int hb
  have j1 := (mg.inner (Mild.const f0)).int hb
  have j2 := (mf.inner (Mild.const g0)).int hb
  have w1 : ∫ x, ⟪f x,g0⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β = ⟪f0,g0⟫_ℝ := word_mean' hb h S u B g0
  have w2 : ∫ x, ⟪g x,f0⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β = ⟪g0,f0⟫_ℝ := by
    simp only [g,g0,f0,r]
    exact word_mean hb h' S v _
  have key : ∫ x, ⟪g x - g0,f x - f0⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β =
      ∫ x, ⟪g x,f x⟫_ℝ ∂cloudy ι (Matrix N N ℂ) β - ⟪g0,f0⟫_ℝ := by
    have e (x : ι → Matrix N N ℂ) : ⟪g x - g0,f x - f0⟫_ℝ =
        ⟪g x,f x⟫_ℝ - ⟪g x,f0⟫_ℝ - (⟪f x,g0⟫_ℝ - ⟪g0,f0⟫_ℝ) := by
      rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (f x) g0]
    simp only [e]
    have t1 : Integrable (fun x => ⟪g x,f x⟫_ℝ - ⟪g x,f0⟫_ℝ) (cloudy ι (Matrix N N ℂ) β) := j0.sub j1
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

/-- A bilinear bound is a bound of the operator norm. -/
theorem norm_le_of_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E →L[ℝ] E}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x y, |⟪y,T x⟫_ℝ| ≤ c * ((‖x‖^2 + ‖y‖^2)/2)) : ‖T‖ ≤ c := by
  refine T.opNorm_le_bound hc fun x => ?_
  rcases eq_or_ne (T x) 0 with e | e
  · rw [e,norm_zero]
    positivity
  have p : 0 < ‖T x‖ := norm_pos_iff.mpr e
  have x0 : x ≠ 0 := fun k => e (by rw [k,map_zero])
  have px : 0 < ‖x‖ := norm_pos_iff.mpr x0
  have q := (le_abs_self _).trans (h x ((‖x‖/‖T x‖) • T x))
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos px p),div_mul_cancel₀ _ p.ne'] at q
  have r : ‖x‖/‖T x‖ * ‖T x‖^2 = ‖x‖ * ‖T x‖ := by field_simp
  rw [r] at q
  refine le_of_mul_le_mul_left (q.trans_eq ?_) px
  ring

end
end Theory.WilsonLoom
