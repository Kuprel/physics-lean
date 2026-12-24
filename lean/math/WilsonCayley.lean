import math.WilsonFrobenius

/-!
# The average of unitary matrices

The average of the unitary matrices u_i with the distinguished index o is

  mid s o u = u_o cay(𝔼 u_o⁻¹ u_i),

where cay M is the Cayley transform (1+S)(1-S)⁻¹ of S = (M-M*)/4. It is unitary, it commutes with
the multiplication by unitary matrices from both sides (`mid_mul`) and with the inverse
(`mid_inv`), and to first order it is the mean value (`mid_linear`). The constants do not depend on
the number of matrices.
-/

set_option autoImplicit false

namespace Theory.WilsonCayley
open Matrix Finset Theory.WilsonFrobenius
open scoped Matrix.Norms.Frobenius InnerProductSpace BigOperators
noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The unitary matrices. -/
abbrev Uni (N : Type) [Fintype N] [DecidableEq N] := Matrix.unitaryGroup N ℂ

instance uniMeasurable : MeasurableSpace (Uni N) := borel _

instance uniBorel : BorelSpace (Uni N) := ⟨rfl⟩

/-! ## Multiplication by unitary matrices -/

section
variable (u v : Uni N) (A B : Matrix N N ℂ)

theorem coe_inv : ((u⁻¹ : Uni N) : Matrix N N ℂ) = (u : Matrix N N ℂ)ᴴ := rfl

theorem star_mul_coe : (u : Matrix N N ℂ)ᴴ * u = 1 := Matrix.mem_unitaryGroup_iff'.mp u.2

theorem coe_mul_star : (u : Matrix N N ℂ) * (u : Matrix N N ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp u.2

theorem norm_uni_mul : ‖(u : Matrix N N ℂ) * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,inner_mul_left,← Matrix.mul_assoc,star_mul_coe,Matrix.one_mul]

theorem norm_mul_uni : ‖A * (u : Matrix N N ℂ)‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,inner_mul_right,Matrix.mul_assoc,coe_mul_star,Matrix.mul_one]

theorem norm_star_mul : ‖(u : Matrix N N ℂ)ᴴ * A‖ = ‖A‖ := norm_uni_mul u⁻¹ A

theorem norm_mul_star : ‖A * (u : Matrix N N ℂ)ᴴ‖ = ‖A‖ := norm_mul_uni u⁻¹ A

theorem norm_uni_sq : ‖(u : Matrix N N ℂ)‖^2 = Fintype.card N := by
  rw [← real_inner_self_eq_norm_sq,inner_def,star_mul_coe,trace_one]
  simp

theorem norm_uni : ‖(u : Matrix N N ℂ)‖ = √(Fintype.card N) := by
  rw [← norm_uni_sq u,Real.sqrt_sq (norm_nonneg _)]

/-- The distance of u⁻¹ v from the identity. -/
theorem norm_inv_mul_sub : ‖((u⁻¹ * v : Uni N) : Matrix N N ℂ) - 1‖ = ‖(v : Matrix N N ℂ) - u‖ := by
  rw [← norm_uni_mul u,mul_sub,mul_one,← Submonoid.coe_mul,mul_inv_cancel_left]

theorem norm_mul_inv_sub : ‖((u * v⁻¹ : Uni N) : Matrix N N ℂ) - 1‖ = ‖(u : Matrix N N ℂ) - v‖ := by
  rw [← norm_mul_uni v,sub_mul,one_mul,← Submonoid.coe_mul,inv_mul_cancel_right]

theorem norm_inv_sub_inv : ‖((u⁻¹ : Uni N) : Matrix N N ℂ) - (v⁻¹ : Uni N)‖ =
    ‖(u : Matrix N N ℂ) - v‖ := by
  rw [coe_inv,coe_inv,← conjTranspose_sub,frobenius_norm_conjTranspose]

theorem norm_inv_sub_one : ‖((u⁻¹ : Uni N) : Matrix N N ℂ) - 1‖ = ‖(u : Matrix N N ℂ) - 1‖ := by
  have h := norm_inv_sub_inv u 1
  rwa [inv_one,Submonoid.coe_one] at h

theorem norm_mul_sub_mul (u v u' v' : Uni N) :
    ‖((u * v : Uni N) : Matrix N N ℂ) - (u' * v' : Uni N)‖ ≤
      ‖(u : Matrix N N ℂ) - u'‖ + ‖(v : Matrix N N ℂ) - v'‖ := by
  have e : ((u * v : Uni N) : Matrix N N ℂ) - (u' * v' : Uni N) =
      ((u : Matrix N N ℂ) - u') * v + u' * ((v : Matrix N N ℂ) - v') := by
    rw [Submonoid.coe_mul,Submonoid.coe_mul]
    noncomm_ring
  rw [e]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul_uni,norm_uni_mul])

theorem norm_mul_sub_one (u v : Uni N) : ‖((u * v : Uni N) : Matrix N N ℂ) - 1‖ ≤
    ‖(u : Matrix N N ℂ) - 1‖ + ‖(v : Matrix N N ℂ) - 1‖ := by
  simpa using norm_mul_sub_mul u v 1 1

theorem norm_conj_sub_one : ‖((v * u * v⁻¹ : Uni N) : Matrix N N ℂ) - 1‖ =
    ‖(u : Matrix N N ℂ) - 1‖ := by
  have e : ((v * u * v⁻¹ : Uni N) : Matrix N N ℂ) - 1 = v * ((u : Matrix N N ℂ) - 1) * (v⁻¹ : Uni N) := by
    rw [mul_sub,sub_mul,mul_one,← Submonoid.coe_mul,← Submonoid.coe_mul,← Submonoid.coe_mul,
      mul_inv_cancel,Submonoid.coe_one]
  rw [e,norm_mul_uni,norm_uni_mul]

instance uniCompact : CompactSpace (Uni N) := by
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have e : ((Matrix.unitaryGroup N ℂ : Submonoid (Matrix N N ℂ)) : Set (Matrix N N ℂ)) =
        {A | Aᴴ * A = 1} := Set.ext fun A => Matrix.mem_unitaryGroup_iff'
    rw [e]
    exact isClosed_eq (by fun_prop) continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨√(Fintype.card N),fun A hA => ?_⟩
    exact (norm_uni ⟨A,hA⟩).le

theorem norm_sub_le_two : ‖(u : Matrix N N ℂ) - v‖ ≤ 2 * √(Fintype.card N) := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_uni,norm_uni]
  ring

end

/-! ## The resolvent of a skew matrix -/

section
variable {S : Matrix N N ℂ}

theorem skew_inner (h : Sᴴ = -S) (A : Matrix N N ℂ) : ⟪A,S * A⟫_ℝ = 0 := by
  have a := inner_mul_left S A A
  rw [h,Matrix.neg_mul,inner_neg_right,real_inner_comm] at a
  linarith only [a]

theorem skew_inner' (h : Sᴴ = -S) (A : Matrix N N ℂ) : ⟪A,A * S⟫_ℝ = 0 := by
  have a := inner_mul_right S A A
  rw [h,Matrix.mul_neg,inner_neg_right,real_inner_comm] at a
  linarith only [a]

theorem norm_le_left (h : Sᴴ = -S) (A : Matrix N N ℂ) : ‖A‖ ≤ ‖(1 - S) * A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sub_mul,one_mul,norm_sub_sq_real,skew_inner h]
  linarith only [sq_nonneg ‖S * A‖]

theorem norm_le_right (h : Sᴴ = -S) (A : Matrix N N ℂ) : ‖A‖ ≤ ‖A * (1 - S)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_sub,mul_one,norm_sub_sq_real,skew_inner' h]
  linarith only [sq_nonneg ‖A * S‖]

theorem skew_det (h : Sᴴ = -S) : IsUnit (1 - S).det := by
  let L : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ := LinearMap.mulLeft ℝ (1 - S)
  have i : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun A hA => by
    have a := norm_le_left h A
    change (1 - S) * A = 0 at hA
    rw [hA,norm_zero] at a
    exact norm_le_zero_iff.mp a
  obtain ⟨B,hB⟩ := LinearMap.injective_iff_surjective.mp i 1
  exact Matrix.isUnit_det_of_right_inverse (B := B) hB

theorem res_left (h : Sᴴ = -S) : (1 - S) * (1 - S)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (skew_det h)

theorem res_right (h : Sᴴ = -S) : (1 - S)⁻¹ * (1 - S) = 1 := Matrix.nonsing_inv_mul _ (skew_det h)

theorem norm_res_mul (h : Sᴴ = -S) (A : Matrix N N ℂ) : ‖(1 - S)⁻¹ * A‖ ≤ ‖A‖ :=
  (norm_le_left h _).trans_eq (by rw [← Matrix.mul_assoc,res_left h,Matrix.one_mul])

theorem norm_mul_res (h : Sᴴ = -S) (A : Matrix N N ℂ) : ‖A * (1 - S)⁻¹‖ ≤ ‖A‖ :=
  (norm_le_right h _).trans_eq (by rw [Matrix.mul_assoc,res_right h,Matrix.mul_one])

end

/-! ## The Cayley transform -/

section
variable (M : Matrix N N ℂ)

/-- A quarter of M - M*. -/
def part : Matrix N N ℂ := (1/4 : ℝ) • (M - Mᴴ)

omit [Fintype N] [DecidableEq N] in
theorem part_skew : (part M)ᴴ = -part M := by
  rw [part,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,← smul_neg,neg_sub]
  simp

omit [Fintype N] [DecidableEq N] in
theorem part_star : part Mᴴ = -part M := by
  rw [part,part,conjTranspose_conjTranspose,← smul_neg,neg_sub]

omit [Fintype N] in
theorem part_sub_one : part (M - 1) = part M := by
  rw [part,part,conjTranspose_sub,conjTranspose_one,sub_sub_sub_cancel_right]

theorem norm_part : ‖part M‖ ≤ ‖M‖ / 2 := by
  rw [part,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have a := norm_sub_le M Mᴴ
  rw [frobenius_norm_conjTranspose] at a
  linarith only [a]

theorem part_conj (g : Uni N) :
    part ((g : Matrix N N ℂ) * M * (g : Matrix N N ℂ)ᴴ) = g * part M * (g : Matrix N N ℂ)ᴴ := by
  rw [part,part,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,mul_smul_comm,
    smul_mul_assoc,mul_sub,sub_mul,← Matrix.mul_assoc]

theorem cayley_alt {S : Matrix N N ℂ} (h : Sᴴ = -S) :
    (1 + S) * (1 - S)⁻¹ = 1 + (2:ℝ) • (S * (1 - S)⁻¹) := by
  have a := res_left h
  rw [sub_mul,one_mul,sub_eq_iff_eq_add] at a
  rw [add_mul,one_mul,two_smul]
  nth_rewrite 1 [a]
  rw [add_assoc]

theorem cayley_mem {S : Matrix N N ℂ} (h : Sᴴ = -S) :
    (1 + S) * (1 - S)⁻¹ ∈ Matrix.unitaryGroup N ℂ := by
  have h' : (-S)ᴴ = -(-S) := by rw [conjTranspose_neg,h]
  have a := res_right h'
  rw [sub_neg_eq_add] at a
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_mul,
    conjTranspose_nonsing_inv,conjTranspose_sub,conjTranspose_add,conjTranspose_one,h,sub_neg_eq_add,
    ← sub_eq_add_neg]
  have c : (1 - S) * (1 + S) = (1 + S) * (1 - S) := by noncomm_ring
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (1 - S),c,Matrix.mul_assoc,res_left h,Matrix.mul_one,a]

/-- The Cayley transform of a quarter of M - M*. -/
def cay : Uni N := ⟨(1 + part M) * (1 - part M)⁻¹,cayley_mem (part_skew M)⟩

theorem cay_val : (cay M : Matrix N N ℂ) = 1 + (2:ℝ) • (part M * (1 - part M)⁻¹) :=
  cayley_alt (part_skew M)

theorem cay_star : cay Mᴴ = (cay M)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Subtype.ext ?_)
  have h := part_skew M
  have h' : (-part M)ᴴ = -(-part M) := by rw [conjTranspose_neg,h]
  have a := res_left h'
  rw [sub_neg_eq_add] at a
  change (1 + part Mᴴ) * (1 - part Mᴴ)⁻¹ * ((1 + part M) * (1 - part M)⁻¹) = 1
  have a' := res_right h'
  rw [sub_neg_eq_add] at a'
  rw [part_star,sub_neg_eq_add,Matrix.mul_assoc,← Matrix.mul_assoc _ (1 + part M),a',
    Matrix.one_mul,← sub_eq_add_neg,res_left h]

theorem cay_conj (g : Uni N) :
    cay ((g : Matrix N N ℂ) * M * (g : Matrix N N ℂ)ᴴ) = g * cay M * g⁻¹ := by
  refine Subtype.ext ?_
  have h := part_skew M
  let S := part M
  have g1 := star_mul_coe g
  have g2 := coe_mul_star g
  have e (T : Matrix N N ℂ) : (g : Matrix N N ℂ) * (1 + T) * (g : Matrix N N ℂ)ᴴ =
      1 + g * T * (g : Matrix N N ℂ)ᴴ := by rw [mul_add,add_mul,mul_one,g2]
  have e' : (g : Matrix N N ℂ) * (1 - S) * (g : Matrix N N ℂ)ᴴ =
      1 - g * S * (g : Matrix N N ℂ)ᴴ := by rw [mul_sub,sub_mul,mul_one,g2]
  have i : (1 - (g : Matrix N N ℂ) * S * (g : Matrix N N ℂ)ᴴ)⁻¹ = g * (1 - S)⁻¹ * (g : Matrix N N ℂ)ᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← e']
    calc _ = (g : Matrix N N ℂ) * (1 - S) * ((g : Matrix N N ℂ)ᴴ * g) * (1 - S)⁻¹ * (g : Matrix N N ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [g1,Matrix.mul_one,Matrix.mul_assoc _ (1 - S),res_left h,Matrix.mul_one,g2]
  change (1 + part ((g : Matrix N N ℂ) * M * (g : Matrix N N ℂ)ᴴ)) *
    (1 - part ((g : Matrix N N ℂ) * M * (g : Matrix N N ℂ)ᴴ))⁻¹ =
      (g : Matrix N N ℂ) * ((1 + S) * (1 - S)⁻¹) * (g : Matrix N N ℂ)ᴴ
  rw [part_conj]
  change (1 + (g : Matrix N N ℂ) * S * (g : Matrix N N ℂ)ᴴ) * (1 - (g : Matrix N N ℂ) * S * (g : Matrix N N ℂ)ᴴ)⁻¹ = _
  rw [i,← e]
  calc _ = (g : Matrix N N ℂ) * (1 + S) * ((g : Matrix N N ℂ)ᴴ * g) * (1 - S)⁻¹ * (g : Matrix N N ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [g1,Matrix.mul_one,Matrix.mul_assoc _ (1 + S)]

theorem cay_one : cay (1 : Matrix N N ℂ) = 1 := by
  refine Subtype.ext ?_
  have e : part (1 : Matrix N N ℂ) = 0 := by rw [part,conjTranspose_one,sub_self,smul_zero]
  rw [cay_val,e,zero_mul,smul_zero,add_zero]
  rfl

theorem cay_cont : Continuous (cay (N := N)) := by
  have cp : Continuous (part (N := N)) := by unfold part; fun_prop
  refine Continuous.subtype_mk ?_ _
  have d (M : Matrix N N ℂ) : (1 - part M).det ≠ 0 := (skew_det (part_skew M)).ne_zero
  have ci : Continuous fun M : Matrix N N ℂ => (1 - part M)⁻¹ := by
    have e : (fun M : Matrix N N ℂ => (1 - part M)⁻¹) =
        fun M => ((1 - part M).det)⁻¹ • (1 - part M).adjugate := by
      funext M
      rw [Matrix.inv_def,Ring.inverse_eq_inv']
    rw [e]
    have c1 : Continuous fun M : Matrix N N ℂ => (1 - part M) := continuous_const.sub cp
    exact (c1.matrix_det.inv₀ d).smul c1.matrix_adjugate
  exact (continuous_const.add cp).mul ci

theorem norm_cay_sub_one : ‖(cay M : Matrix N N ℂ) - 1‖ ≤ ‖M - 1‖ := by
  have a := norm_mul_res (part_skew M) (part M)
  have b := norm_part (M - 1)
  rw [part_sub_one] at b
  rw [cay_val,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [a,b]

/-- The Cayley transform is 1 + (M-M*)/2 up to a square. -/
theorem norm_cay_linear : ‖(cay M : Matrix N N ℂ) - 1 - (2:ℝ) • part M‖ ≤ ‖M - 1‖^2 / 2 := by
  have h := part_skew M
  have b := norm_part (M - 1)
  rw [part_sub_one] at b
  have e : (cay M : Matrix N N ℂ) - 1 - (2:ℝ) • part M =
      (2:ℝ) • (part M * (part M * (1 - part M)⁻¹)) := by
    have a := res_left h
    rw [sub_mul,one_mul,sub_eq_iff_eq_add] at a
    rw [cay_val,add_sub_cancel_left,← smul_sub]
    congr 1
    nth_rewrite 1 [a]
    rw [mul_add,mul_one,add_sub_cancel_left]
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have c := (norm_mul_le (part M) (part M * (1 - part M)⁻¹)).trans
    (mul_le_mul_of_nonneg_left (norm_mul_res h _) (norm_nonneg _))
  have p := norm_nonneg (part M)
  nlinarith only [b,c,p]

end

/-! ## The average -/

section
variable {ι : Type*} (s : Finset ι) (o : ι) (u : ι → Uni N)

/-- The average of unitary matrices with the distinguished index o. -/
def mid : Uni N := u o * cay (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ))

variable {s o u}

/-- The average commutes with multiplication from both sides. -/
theorem mid_mul (g h : Uni N) : mid s o (fun i => g * u i * h) = g * mid s o u * h := by
  have e : (𝔼 i ∈ s, (((g * u o * h)⁻¹ * (g * u i * h) : Uni N) : Matrix N N ℂ)) =
      ((h⁻¹ : Uni N) : Matrix N N ℂ) * (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)) *
        ((h⁻¹ : Uni N) : Matrix N N ℂ)ᴴ := by
    rw [mul_expect,expect_mul]
    refine expect_congr rfl fun i _ => ?_
    rw [← coe_inv,← Submonoid.coe_mul,← Submonoid.coe_mul]
    congr 1
    group
  rw [mid,e,cay_conj,mid]
  group

theorem mid_left (g : Uni N) : mid s o (fun i => g * u i) = g * mid s o u := by
  simpa using mid_mul (s := s) (o := o) (u := u) g 1

theorem mid_right (h : Uni N) : mid s o (fun i => u i * h) = mid s o u * h := by
  simpa using mid_mul (s := s) (o := o) (u := u) 1 h

omit [Fintype N] [DecidableEq N] in
theorem star_expect (f : ι → Matrix N N ℂ) : (𝔼 i ∈ s, f i)ᴴ = 𝔼 i ∈ s, (f i)ᴴ :=
  map_expect (conjTransposeLinearEquiv N N ℚ≥0 ℂ).toLinearMap f s

theorem mid_inv : mid s o (fun i => (u i)⁻¹) = (mid s o u)⁻¹ := by
  have e : (𝔼 i ∈ s, ((((u o)⁻¹)⁻¹ * (u i)⁻¹ : Uni N) : Matrix N N ℂ)) =
      (u o : Matrix N N ℂ) * (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ))ᴴ *
        (u o : Matrix N N ℂ)ᴴ := by
    rw [star_expect,mul_expect,expect_mul]
    refine expect_congr rfl fun i _ => ?_
    rw [← coe_inv,← coe_inv,← Submonoid.coe_mul,← Submonoid.coe_mul]
    congr 1
    group
  rw [mid,e,cay_conj,cay_star,mid]
  group

theorem mid_const (hs : s.Nonempty) (g : Uni N) : mid s o (fun _ => g) = g := by
  rw [mid,expect_const hs,inv_mul_cancel,Submonoid.coe_one,cay_one,mul_one]

theorem mid_congr {v : ι → Uni N} (ho : o ∈ s) (h : ∀ i ∈ s, u i = v i) :
    mid s o u = mid s o v := by
  rw [mid,mid,h o ho,expect_congr rfl fun i hi => by rw [h i hi]]

theorem mid_equiv {κ : Type*} {t : Finset κ} (e : ι ≃ κ) (h : ∀ i, i ∈ s ↔ e i ∈ t) (v : κ → Uni N) :
    mid s o (fun i => v (e i)) = mid t (e o) v := by
  rw [mid,mid]
  congr 2
  exact expect_equiv e h fun i _ => rfl

theorem mid_cont {X : Type*} [TopologicalSpace X] {f : X → ι → Uni N}
    (hf : ∀ i, Continuous fun x => f x i) : Continuous fun x => mid s o (f x) := by
  unfold mid
  refine (hf o).mul (cay_cont.comp ?_)
  simp only [expect]
  refine Continuous.const_smul (M := ℚ≥0) (α := Matrix N N ℂ) (continuous_finsetSum _ fun i _ => ?_) _
  exact continuous_subtype_val.comp ((hf o).inv.mul (hf i))

theorem norm_mean (f : ι → Matrix N N ℂ) : ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ := by
  refine le_expect_of_subadditive norm_zero norm_add_le fun n A => ?_
  rw [← NNRat.cast_smul_eq_nnqsmul ℝ,← NNRat.cast_smul_eq_nnqsmul ℝ,norm_smul,
    Real.norm_of_nonneg (NNRat.cast_nonneg _),smul_eq_mul]

/-- The average is close to each member if the members are close to each other. -/
theorem norm_mid_sub : ‖(mid s o u : Matrix N N ℂ) - u o‖ ≤
    𝔼 i ∈ s, ‖(u i : Matrix N N ℂ) - u o‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have e : part (0 : Matrix N N ℂ) = 0 := by rw [part,conjTranspose_zero,sub_self,smul_zero]
    have a : cay (0 : Matrix N N ℂ) = 1 := Subtype.ext (by
      rw [cay_val,e,zero_mul,smul_zero,add_zero]
      rfl)
    rw [mid,expect_empty,a,mul_one,sub_self,norm_zero,expect_empty]
  rw [← norm_inv_mul_sub,mid,inv_mul_cancel_left]
  refine (norm_cay_sub_one _).trans ?_
  have e : (𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)) - 1 =
      𝔼 i ∈ s, ((((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) - 1) := by
    rw [expect_sub_distrib,expect_const hs]
  rw [e]
  refine (norm_mean _).trans_eq (expect_congr rfl fun i _ => ?_)
  exact norm_inv_mul_sub _ _

/-- **To first order the average is the mean value.** -/
theorem mid_linear (hs : s.Nonempty) :
    ‖(mid s o u : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, ((u i : Matrix N N ℂ) - 1)‖ ≤
      4 * (‖(u o : Matrix N N ℂ) - 1‖^2 + 𝔼 i ∈ s, ‖(u i : Matrix N N ℂ) - 1‖^2) := by
  let a (i : ι) : Matrix N N ℂ := (u i : Matrix N N ℂ) - 1
  let b : Matrix N N ℂ := (u o : Matrix N N ℂ) - 1
  let M : Matrix N N ℂ := 𝔼 i ∈ s, (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)
  let x := ‖b‖
  let y := 𝔼 i ∈ s, ‖a i‖
  let z := 𝔼 i ∈ s, ‖a i‖^2
  have x0 : 0 ≤ x := norm_nonneg _
  have y0 : 0 ≤ y := expect_nonneg fun _ _ => norm_nonneg _
  have yz : y^2 ≤ z := by
    have c : (0:ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have k := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖a i‖)
    change (𝔼 i ∈ s, ‖a i‖)^2 ≤ 𝔼 i ∈ s, ‖a i‖^2
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,div_pow,div_le_div_iff₀ (by positivity) c]
    nlinarith only [k,c]
  have unit (v : Uni N) : ((v : Matrix N N ℂ) - 1)ᴴ = -((v : Matrix N N ℂ) - 1) -
      ((v : Matrix N N ℂ) - 1)ᴴ * ((v : Matrix N N ℂ) - 1) := by
    have k := star_mul_coe v
    have e : ((v : Matrix N N ℂ) - 1)ᴴ * ((v : Matrix N N ℂ) - 1) =
        (v : Matrix N N ℂ)ᴴ * (v : Matrix N N ℂ) - (v : Matrix N N ℂ)ᴴ - (v : Matrix N N ℂ) + 1 := by
      rw [conjTranspose_sub,conjTranspose_one]
      noncomm_ring
    rw [e,k,conjTranspose_sub,conjTranspose_one]
    abel
  have m1 : ‖M - 1‖ ≤ x + y := by
    have e : M - 1 = 𝔼 i ∈ s, ((((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) - 1) := by
      rw [expect_sub_distrib,expect_const hs]
    rw [e]
    refine (norm_mean _).trans ?_
    have k : ∀ i ∈ s, ‖(((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) - 1‖ ≤ x + ‖a i‖ := fun i _ => by
      rw [norm_inv_mul_sub]
      have e : (u i : Matrix N N ℂ) - u o = a i - b := (sub_sub_sub_cancel_right _ _ _).symm
      rw [e,add_comm]
      exact norm_sub_le _ _
    refine (expect_le_expect k).trans_eq ?_
    rw [expect_add_distrib,expect_const hs]
  have p1 : ‖(2:ℝ) • part M - (𝔼 i ∈ s, a i - b)‖ ≤ x^2 + z := by
    have e : (2:ℝ) • part M - (𝔼 i ∈ s, a i - b) = 𝔼 i ∈ s,
        (1/2 : ℝ) • ((a i)ᴴ * a i - bᴴ * b + (bᴴ * a i - (a i)ᴴ * b)) := by
      have l : (2:ℝ) • part M = 𝔼 i ∈ s, (1/2 : ℝ) •
          ((((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) - (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)ᴴ) := by
        rw [← smul_expect,expect_sub_distrib,← star_expect,part,smul_smul]
        norm_num
        rfl
      have r : 𝔼 i ∈ s, a i - b = 𝔼 i ∈ s, (a i - b) := by
        rw [expect_sub_distrib s a fun _ => b,expect_const hs]
      rw [l,r,← expect_sub_distrib]
      refine expect_congr rfl fun i _ => ?_
      have k1 : (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ) = (1 + bᴴ) * (1 + a i) := by
        rw [Submonoid.coe_mul,coe_inv]
        change _ = (1 + ((u o : Matrix N N ℂ) - 1)ᴴ) * (1 + ((u i : Matrix N N ℂ) - 1))
        rw [conjTranspose_sub,conjTranspose_one,add_sub_cancel,add_sub_cancel]
      have k2 : (((u o)⁻¹ * u i : Uni N) : Matrix N N ℂ)ᴴ = (1 + (a i)ᴴ) * (1 + b) := by
        rw [k1,conjTranspose_mul,conjTranspose_add,conjTranspose_add,conjTranspose_one,
          conjTranspose_conjTranspose]
      have h1 : bᴴ = -b - bᴴ * b := unit (u o)
      have h2 : (a i)ᴴ = -a i - (a i)ᴴ * a i := unit (u i)
      rw [k2,k1]
      have t1 : (1 + bᴴ) * (1 + a i) - (1 + (a i)ᴴ) * (1 + b) =
          bᴴ - b + (a i - (a i)ᴴ) + (bᴴ * a i - (a i)ᴴ * b) := by noncomm_ring
      have t2 : bᴴ - b = -(2:ℝ) • b - bᴴ * b := by
        refine (congrArg (· - b) h1).trans ?_
        rw [neg_smul,two_smul]
        abel
      have t3 : a i - (a i)ᴴ = (2:ℝ) • a i + (a i)ᴴ * a i := by
        refine (congrArg (a i - ·) h2).trans ?_
        rw [two_smul]
        abel
      rw [t1,t2,t3]
      module
    rw [e]
    refine (norm_mean _).trans ?_
    have k : ∀ i ∈ s, ‖(1/2 : ℝ) • ((a i)ᴴ * a i - bᴴ * b + (bᴴ * a i - (a i)ᴴ * b))‖ ≤
        x^2 + ‖a i‖^2 := fun i _ => by
      have n1 := norm_mul_le (a i)ᴴ (a i)
      have n2 := norm_mul_le bᴴ b
      have n3 := norm_mul_le bᴴ (a i)
      have n4 := norm_mul_le (a i)ᴴ b
      rw [frobenius_norm_conjTranspose] at n1 n2 n3 n4
      have q := (norm_add_le ((a i)ᴴ * a i - bᴴ * b) (bᴴ * a i - (a i)ᴴ * b)).trans
        (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
      rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
      change _ ≤ ‖b‖^2 + ‖a i‖^2
      nlinarith only [n1,n2,n3,n4,q,sq_nonneg (‖b‖ - ‖a i‖)]
    refine (expect_le_expect k).trans_eq ?_
    rw [expect_add_distrib,expect_const hs]
  have p2 := norm_cay_linear M
  have p3 := norm_cay_sub_one M
  have e : (mid s o u : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i =
      ((2:ℝ) • part M - (𝔼 i ∈ s, a i - b)) + ((cay M : Matrix N N ℂ) - 1 - (2:ℝ) • part M) +
        b * ((cay M : Matrix N N ℂ) - 1) := by
    have k : (mid s o u : Matrix N N ℂ) = (1 + b) * (cay M : Matrix N N ℂ) := by
      change _ = (1 + ((u o : Matrix N N ℂ) - 1)) * _
      rw [add_sub_cancel]
      rfl
    rw [k]
    noncomm_ring
  change ‖(mid s o u : Matrix N N ℂ) - 1 - 𝔼 i ∈ s, a i‖ ≤ 4 * (x^2 + z)
  rw [e]
  have q := (norm_add_le ((2:ℝ) • part M - (𝔼 i ∈ s, a i - b) +
    ((cay M : Matrix N N ℂ) - 1 - (2:ℝ) • part M)) (b * ((cay M : Matrix N N ℂ) - 1))).trans
      (add_le_add (norm_add_le _ _) ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (p3.trans m1) (norm_nonneg _))))
  have m2 : ‖M - 1‖^2 ≤ (x+y)^2 := pow_le_pow_left₀ (norm_nonneg _) m1 2
  change _ ≤ _ + _ + x * (x + y) at q
  nlinarith only [q,p1,p2,m2,yz,x0,y0,sq_nonneg (x-y)]

end

end
end Theory.WilsonCayley
