import FromAxioms.SphereLie

/-!
# A maximal commuting family and the trace identity for its root spaces
-/

namespace FromAxioms.SphereCartan
open Matrix Set ThreeDimensions Turns SphereLie
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section

variable {n : ℕ}
local notation "M" => Matrix (Coord n) (Coord n) ℝ
local notation "C" => Matrix (Coord n) (Coord n) ℂ
local notation "V" => Coord n → ℂ
variable {G : Set (Matrix (Coord n) (Coord n) ℝ)} (h : TransitiveRotations G)

open Complex (I)

def lift {ι κ : Type} (A : Matrix ι κ ℝ) := A.map Complex.ofReal
def cv {ι : Type} (x : ι → ℝ) : ι → ℂ := fun i => x i

@[simp] theorem lift_mul {ι κ μ : Type} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) : lift (A * B) = lift A * lift B :=
  Matrix.map_mul (f := Complex.ofRealHom)

@[simp] theorem lift_zero {ι κ : Type} : lift (0 : Matrix ι κ ℝ) = 0 := by
  ext; simp [lift]

@[simp] theorem lift_add (A B : M) : lift (A + B) = lift A + lift B := by
  ext; simp [lift]

@[simp] theorem lift_sub (A B : M) : lift (A - B) = lift A - lift B := by
  ext; simp [lift]

@[simp] theorem lift_smul (r : ℝ) (A : M) : lift (r • A) = (r : ℂ) • lift A := by
  ext; simp [lift]

@[simp] theorem lift_adj {ι κ : Type} (A : Matrix ι κ ℝ) : (lift A)ᴴ = lift Aᵀ := by
  ext; simp [lift]

@[simp] theorem lift_mulVec {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    lift A *ᵥ cv x = cv (A *ᵥ x) := by
  funext i; simp [lift, cv, mulVec, dotProduct]

theorem parts {A B : M} (he : lift A + I • lift B = 0) : A = 0 ∧ B = 0 := by
  have hv (i j) := congrFun (congrFun he i) j
  constructor
  · ext i j
    simpa [lift] using congrArg Complex.re (hv i j)
  · ext i j
    simpa [lift] using congrArg Complex.im (hv i j)

def space (h : TransitiveRotations G) : Submodule ℂ C where
  carrier := {Z | ∃ A ∈ algebra h, ∃ B ∈ algebra h, Z = lift A + I • lift B}
  zero_mem' := ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,B,hB,rfl⟩ ⟨D,hD,E,hE,rfl⟩
    exact ⟨_,(algebra h).add_mem hA hD,_,(algebra h).add_mem hB hE,by
      rw [lift_add,lift_add,smul_add]; abel⟩
  smul_mem' := by
    rintro z _ ⟨A,hA,B,hB,rfl⟩
    refine ⟨_,(algebra h).sub_mem ((algebra h).smul_mem z.re hA)
      ((algebra h).smul_mem z.im hB),_,(algebra h).add_mem ((algebra h).smul_mem z.im hA)
      ((algebra h).smul_mem z.re hB),?_⟩
    simp only [lift_add,lift_sub,lift_smul,smul_add,smul_smul]
    rw [show z * I = (z.re : ℂ) * I - z.im by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_mul, mul_assoc, Complex.I_mul_I]; ring]
    conv_lhs => lhs; rw [← Complex.re_add_im z]
    module

theorem mem_lift {A : M} : lift A ∈ space h ↔ A ∈ algebra h := by
  constructor
  · rintro ⟨B,hB,D,_,he⟩
    have hv := (parts (A := B-A) (B := D) (by rw [lift_sub,he]; abel)).1
    exact sub_eq_zero.mp hv ▸ hB
  · exact fun ha => ⟨_,ha,0,Submodule.zero_mem _,by simp⟩

theorem cskew {A : C} (ha : A ∈ space h) : Aᵀ = -A := by
  obtain ⟨B,hB,D,hD,rfl⟩ := ha
  ext i j
  have hb := congrFun (congrFun (skew h hB) i) j
  have hd := congrFun (congrFun (skew h hD) i) j
  simp only [transpose_apply] at hb hd
  simp [lift,hb,hd,add_comm]

theorem adj_mem {A : C} (ha : A ∈ space h) : Aᴴ ∈ space h := by
  obtain ⟨B,hB,D,hD,rfl⟩ := ha
  rw [conjTranspose_add,conjTranspose_smul,lift_adj,lift_adj]
  exact (space h).add_mem ((mem_lift h).mpr ((skew h hB).symm ▸ (algebra h).neg_mem hB))
    ((space h).smul_mem _ ((mem_lift h).mpr ((skew h hD).symm ▸ (algebra h).neg_mem hD)))

theorem closed_comm {A B : C} (ha : A ∈ space h) (hb : B ∈ space h) :
    A * B - B * A ∈ space h := by
  obtain ⟨J,hJ,K,hK,rfl⟩ := ha
  obtain ⟨P,hP,Q,hQ,rfl⟩ := hb
  have hb' {X Y : M} (hx : X ∈ algebra h) (hy : Y ∈ algebra h) :
      lift X * lift Y - lift Y * lift X ∈ space h := by
    simpa using (mem_lift h).mpr (bracket h hx hy)
  have hs := (space h).add_mem ((space h).add_mem (hb' hJ hP)
    ((space h).smul_mem I (hb' hJ hQ))) ((space h).add_mem
    ((space h).smul_mem I (hb' hK hP)) ((space h).smul_mem I ((space h).smul_mem I (hb' hK hQ))))
  convert hs using 1
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add]
  abel

theorem maximal (L : Submodule ℝ M) :
    ∃ P : Submodule ℝ M, P ≤ L ∧ (∀ A ∈ P, ∀ B ∈ P, A * B = B * A) ∧
      ∀ A ∈ L, (∀ B ∈ P, A * B = B * A) → A ∈ P := by
  classical
  let ok (P : Submodule ℝ M) := P ≤ L ∧ ∀ A ∈ P, ∀ B ∈ P, A * B = B * A
  let d (k : ℕ) := ∃ P, ok P ∧ Module.finrank ℝ P = k
  have hz : d 0 := ⟨⊥,⟨bot_le,by simp⟩,by simp⟩
  obtain ⟨P,hp,he⟩ := Nat.findGreatest_spec (Nat.zero_le (Module.finrank ℝ M)) hz
  refine ⟨P,hp.1,hp.2,?_⟩
  intro A ha hc
  let Q := P ⊔ ℝ ∙ A
  have hq : ok Q := by
    refine ⟨sup_le hp.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha)),?_⟩
    intro B hb D hd
    obtain ⟨b,hb1,c,hc',rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨e,he,f,hf,rfl⟩ := Submodule.mem_sup.mp hd
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hc'
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hf
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      hp.2 b hb1 e he,hc b hb1,hc e he, smul_add, smul_smul,mul_comm s t]
    abel
  have hle : Module.finrank ℝ Q ≤ Module.finrank ℝ P := by
    rw [he]
    exact le_of_not_gt fun hgt =>
      Nat.findGreatest_is_greatest hgt Q.finrank_le ⟨Q,hq,rfl⟩
  rw [Submodule.eq_of_le_of_finrank_le (show P ≤ Q from le_sup_left) hle]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self A)

def flat {ι 𝕜 : Type} [RCLike 𝕜] : Matrix ι ι 𝕜 ≃ₗ[𝕜] EuclideanSpace 𝕜 (ι × ι) :=
  (Matrix.ofLinearEquiv 𝕜).symm.trans
    ((LinearEquiv.curry 𝕜 𝕜 ι ι).symm.trans (WithLp.linearEquiv 2 𝕜 _).symm)

theorem flat_inner {ι 𝕜 : Type} [RCLike 𝕜] [Fintype ι] (A B : Matrix ι ι 𝕜) :
    inner 𝕜 (flat A) (flat B) = (B * Aᴴ).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  rfl

theorem basis (P : Submodule ℝ M) :
    ∃ (r : ℕ) (b : Fin r → M), (∀ i, b i ∈ P) ∧
      ∀ A ∈ P, ∑ i, (A * (b i)ᵀ).trace • b i = A := by
  let F := (flat (ι := Coord n) (𝕜 := ℝ)).submoduleMap P
  let b := stdOrthonormalBasis ℝ (P.map flat.toLinearMap)
  refine ⟨_,fun i => (F.symm (b i)).val,fun i => (F.symm (b i)).property,?_⟩
  intro A ha
  let x : P := ⟨A,ha⟩
  have he := congrArg (fun v => (F.symm v).val) (b.sum_repr (F x))
  have hk (i) : b.repr (F x) i = (A * (F.symm (b i)).valᵀ).trace := by
    rw [b.repr_apply_apply, ← F.apply_symm_apply (b i)]
    change inner ℝ (flat (F.symm (b i)).val) (flat A) = _
    rw [flat_inner]
    simp
  simpa only [map_sum,map_smul,hk,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    LinearEquiv.symm_apply_apply] using he

variable {r : ℕ}

/-- An orthonormal basis of a maximal commuting subalgebra. The expansion
property expresses both maximality and the trace normalization used below. -/
structure Torus (h : TransitiveRotations G) (r : ℕ) where
  b : Fin r → Matrix (Coord n) (Coord n) ℝ
  gen : ∀ i, b i ∈ algebra h
  mul : ∀ i j, b i * b j = b j * b i
  expand : ∀ A ∈ algebra h, (∀ i, b i * A = A * b i) →
    ∑ i, (A * (b i)ᵀ).trace • b i = A

theorem exists_torus : ∃ r, Nonempty (Torus h r) := by
  obtain ⟨P,hp,hc,he⟩ := maximal (algebra h)
  obtain ⟨r,b,hb,hd⟩ := basis P
  refine ⟨r,⟨b,fun i => hp (hb i),fun i j => hc _ (hb i) _ (hb j),?_⟩⟩
  intro A ha hm
  apply hd A
  apply he A ha
  intro B hB
  rw [← hd _ hB, Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hm]

namespace Torus
variable {h} (T : Torus h r)

def H (i : Fin r) := I • lift (T.b i)

theorem H_mem (i) : T.H i ∈ space h :=
  (space h).smul_mem _ ((mem_lift h).mpr (T.gen i))

@[simp] theorem H_adj (i) : (T.H i)ᴴ = T.H i := by
  rw [H,conjTranspose_smul,lift_adj,skew h (T.gen i)]
  have ht (A : M) : lift (-A) = -lift A := by ext; simp [lift]
  simp [ht]

theorem H_mul (i j) : T.H i * T.H j = T.H j * T.H i := by
  simp only [H,Matrix.smul_mul, Matrix.mul_smul,← lift_mul,T.mul i j]

theorem expand_lift {A : M} (ha : A ∈ algebra h) (hc : ∀ i, T.b i * A = A * T.b i) :
    ∑ i, (lift A * T.H i).trace • T.H i = lift A := by
  have hs : lift (∑ i, (A * (T.b i)ᵀ).trace • T.b i) = lift A :=
    congrArg lift (T.expand A ha hc)
  refine Eq.trans ?_ hs
  have hsum (f : Fin r → M) : lift (∑ i, f i) = ∑ i, lift (f i) := by
    ext i j
    simp [lift, Matrix.sum_apply]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [H,Matrix.mul_smul, Matrix.trace_smul,← lift_mul,smul_smul, lift_smul, skew h (T.gen i)]
  have ht (B : M) : (lift B).trace = B.trace := by simp [lift,Matrix.trace]
  rw [ht, Matrix.mul_neg, Matrix.trace_neg, Complex.ofReal_neg, smul_eq_mul]
  congr 1
  rw [mul_comm _ I, ← mul_assoc, Complex.I_mul_I,neg_one_mul]

theorem expansion {X : C} (hx : X ∈ space h) (hc : ∀ i, T.H i * X = X * T.H i) :
    ∑ i, (X * T.H i).trace • T.H i = X := by
  obtain ⟨A,hA,B,hB,rfl⟩ := hx
  have hh (i) : T.b i * A = A * T.b i ∧ T.b i * B = B * T.b i := by
    have he := hc i
    rw [H,Matrix.smul_mul,Matrix.mul_smul] at he
    have ht := smul_right_injective _ Complex.I_ne_zero he
    have hz : lift (T.b i * A - A * T.b i) + I • lift (T.b i * B - B * T.b i) = 0 := by
      simp only [lift_sub, lift_mul, smul_sub]
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] at ht
      exact (by rw [← sub_eq_zero] at ht; convert ht using 1; abel)
    exact ⟨sub_eq_zero.mp (parts hz).1,sub_eq_zero.mp (parts hz).2⟩
  simp only [Matrix.add_mul,Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,add_smul,
    smul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum,
    T.expand_lift hA (fun i => (hh i).1), T.expand_lift hB (fun i => (hh i).2)]

local notation "E" => EuclideanSpace ℝ (Fin r)

def Vec (a : E) (v : V) : Prop :=
  ∀ i, T.H i *ᵥ v = (a i : ℂ) • v

def Root (a : E) (X : C) : Prop :=
  X ∈ space h ∧ ∀ i, T.H i * X - X * T.H i = (a i : ℂ) • X

def W : Set E := {a | a ≠ 0 ∧ ∃ v : V, v ≠ 0 ∧ T.Vec a v}
def R : Set E := {a | a ≠ 0 ∧ ∃ X : C, X ≠ 0 ∧ T.Root a X}

variable {T} {a b : EuclideanSpace ℝ (Fin r)}
  {v w : Coord n → ℂ} {X Y : Matrix (Coord n) (Coord n) ℂ}

theorem Root.adj (hx : T.Root a X) : T.Root (-a) Xᴴ := by
  refine ⟨adj_mem h hx.1, fun i => ?_⟩
  have ht := congrArg Matrix.conjTranspose (hx.2 i)
  simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,H_adj] at ht
  rw [← neg_sub,ht]
  simp

theorem Root.move (hx : T.Root a X) (hv : T.Vec b v) : T.Vec (a+b) (X *ᵥ v) := by
  intro i
  rw [Matrix.mulVec_mulVec, sub_eq_iff_eq_add.mp (hx.2 i), Matrix.add_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv i, Matrix.mulVec_smul]
  simp [add_smul]

theorem Root.comm (hx : T.Root a X) (hy : T.Root b Y) :
    T.Root (a+b) (X*Y-Y*X) := by
  refine ⟨closed_comm h hx.1 hy.1, fun i => ?_⟩
  have he : T.H i * (X * Y - Y * X) - (X * Y - Y * X) * T.H i =
      (T.H i * X - X * T.H i)*Y - Y*(T.H i * X - X * T.H i) +
      (X*(T.H i * Y - Y * T.H i) - (T.H i * Y - Y * T.H i)*X) := by noncomm_ring
  rw [he,hx.2 i,hy.2 i]
  simp only [PiLp.add_apply,Complex.ofReal_add,add_smul,smul_sub,Matrix.smul_mul,
    Matrix.mul_smul]
  abel

def axisSum (T : Torus h r) (a : E) := ∑ i, (a i : ℂ) • T.H i

/-- Opposite root spaces bracket into the commuting algebra. Cyclicity
of the trace gives the coefficients in its chosen basis. -/
theorem Root.formula (hx : T.Root a X) (hy : T.Root a Y) :
    X * Yᴴ - Yᴴ * X = (X * Yᴴ).trace • T.axisSum a := by
  have hz := hx.comm hy.adj
  rw [add_neg_cancel] at hz
  have he (i) : T.H i * (X * Yᴴ - Yᴴ * X) = (X * Yᴴ - Yᴴ * X) * T.H i :=
    sub_eq_zero.mp (by simpa using hz.2 i)
  rw [← T.expansion hz.1 he,axisSum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ht : ((X * Yᴴ - Yᴴ * X) * T.H i).trace =
      ((T.H i * X - X * T.H i) * Yᴴ).trace := by
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,
      trace_mul_cycle X,trace_mul_cycle Yᴴ,trace_mul_cycle (T.H i) Yᴴ]
  rw [ht,hx.2,Matrix.smul_mul, Matrix.trace_smul,smul_eq_mul,smul_smul,mul_comm]

theorem Vec.axis (hv : T.Vec b v) (a : E) : T.axisSum a *ᵥ v = (⟪a,b⟫ : ℂ) • v := by
  simp only [axisSum,Matrix.sum_mulVec,Matrix.smul_mulVec,hv _,smul_smul,← Finset.sum_smul]
  congr 1
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem Root.axis (hy : T.Root b Y) (a : E) :
    T.axisSum a * Y - Y * T.axisSum a = (⟪a,b⟫ : ℂ) • Y := by
  simp only [axisSum,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib, ← smul_sub, hy.2 _,smul_smul,← Finset.sum_smul]
  congr 1
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

theorem Root.ad_weight (hx : T.Root a X) (hy : T.Root b Y) :
    (X*Xᴴ-Xᴴ*X)*Y - Y*(X*Xᴴ-Xᴴ*X) = ((X*Xᴴ).trace * ↑⟪a,b⟫) • Y := by
  rw [hx.formula hx, Matrix.smul_mul,Matrix.mul_smul, ← smul_sub, hy.axis,smul_smul]

theorem trace_form (X : C) : (X * Xᴴ).trace = (↑‖flat X‖ : ℂ) ^ 2 := by
  rw [← flat_inner, inner_self_eq_norm_sq_to_K]
  rfl

theorem trace_pos (hx : X ≠ 0) : (X * Xᴴ).trace ≠ 0 := by
  simp [trace_form, hx]

theorem adtrace (X Y Z : C) :
    ((X*Y-Y*X) * Zᴴ).trace = (Y * (Xᴴ*Z-Z*Xᴴ)ᴴ).trace := by
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc,trace_mul_cycle' X]
  rw [trace_mul_cycle']

theorem Root.norm_identity (hx : T.Root a X) (hy : T.Root b Y) :
    ‖flat X‖^2 * ⟪a,b⟫ * ‖flat Y‖^2 =
      ‖flat (Xᴴ*Y-Y*Xᴴ)‖^2 - ‖flat (X*Y-Y*X)‖^2 := by
  have he := congrArg (fun Z : C => (Z * Yᴴ).trace) (hx.ad_weight hy)
  have h1 : (X*Xᴴ-Xᴴ*X)*Y - Y*(X*Xᴴ-Xᴴ*X) =
      X*(Xᴴ*Y-Y*Xᴴ)-(Xᴴ*Y-Y*Xᴴ)*X - (Xᴴ*(X*Y-Y*X)-(X*Y-Y*X)*Xᴴ) := by
    noncomm_ring
  rw [h1, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at he
  rw [adtrace X _ Y, adtrace Xᴴ _ Y,conjTranspose_conjTranspose] at he
  apply Complex.ofReal_injective
  push_cast
  simpa only [trace_form] using he.symm

theorem lower (hx : T.Root a X) (hy : T.Root b Y)
    (hn : X ≠ 0) (hp : 0 < ⟪a,b⟫) (hz : Xᴴ*Y-Y*Xᴴ = 0) : Y = 0 := by
  by_contra hm
  have he := hx.norm_identity hy
  rw [hz,map_zero,norm_zero] at he
  have hu : 0 < ‖flat X‖ := norm_pos_iff.mpr (by simpa using hn)
  have hv : 0 < ‖flat Y‖ := norm_pos_iff.mpr (by simpa using hm)
  have hw : 0 < ‖flat X‖^2 * ⟪a,b⟫ * ‖flat Y‖^2 := by positivity
  nlinarith [sq_nonneg ‖flat (X*Y-Y*X)‖]

/-- Subtract the component parallel to X. The remainder is killed by the
lowering operator, which has trivial kernel at a positive weight. -/
theorem Root.line (hx : T.Root a X) (hy : T.Root a Y) (ha : a ≠ 0) (hn : X ≠ 0) :
    ∃ c : ℂ, Y = c • X := by
  let c := (Y * Xᴴ).trace / (X * Xᴴ).trace
  have hh : T.Root a (Y - c • X) := by
    refine ⟨(space h).sub_mem hy.1 ((space h).smul_mem _ hx.1), fun i => ?_⟩
    rw [Matrix.mul_sub,Matrix.sub_mul, Matrix.smul_mul,Matrix.mul_smul,smul_sub,
      ← hy.2, smul_comm _ c, ← hx.2, smul_sub]
    abel
  refine ⟨c,sub_eq_zero.mp (lower hx hh hn (real_inner_self_pos.mpr ha) ?_)⟩
  rw [← neg_sub,hh.formula hx, Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, show c * _ = _ from div_mul_cancel₀ _ (trace_pos hn)]
  simp

theorem no_double {a : E} (hr : a ∈ T.R) : a+a ∉ T.R := by
  obtain ⟨hh,X,hx,hX⟩ := hr
  rintro ⟨_,Y,hy,hY⟩
  apply hy
  apply lower hX hY hx
  · rw [inner_add_right]
    exact add_pos (real_inner_self_pos.mpr hh) (real_inner_self_pos.mpr hh)
  have hc := hX.adj.comm hY
  rw [neg_add_cancel_left] at hc
  obtain ⟨c,he⟩ := hX.line hc hh hx
  have hz := adtrace Xᴴ Y X
  rw [he,Matrix.smul_mul, Matrix.trace_smul,smul_eq_mul,conjTranspose_conjTranspose] at hz
  simp [trace_pos hx] at hz
  rw [he,hz,zero_smul]

theorem orthogonal_sum (ha : a ∈ T.R) (_hb : b ∈ T.R) (ho : ⟪a,b⟫ = 0)
    (hm : b-a ∈ T.R) : a+b ∈ T.R := by
  obtain ⟨ha,X,hx,hX⟩ := ha
  obtain ⟨_,Z,hz,hZ⟩ := hm
  have hp := real_inner_self_pos.mpr ha
  have hh : X*Z-Z*X ≠ 0 := by
    intro he
    apply hz
    apply lower hX.adj hZ
    · simpa using hx
    · rw [inner_neg_left, inner_sub_right,ho]; linarith
    · rwa [conjTranspose_conjTranspose]
  have hw := hX.comm hZ
  rw [add_sub_cancel] at hw
  have hs : a+b ≠ 0 := by
    intro he
    have h' : ⟪a,a+b⟫ = 0 := by rw [he, inner_zero_right]
    rw [inner_add_right,ho] at h'
    linarith
  refine ⟨hs,_,?_,hX.comm hw⟩
  intro he
  have hq := hX.norm_identity hw
  rw [ho,he,map_zero,norm_zero] at hq
  have he' : Xᴴ * (X * Z - Z * X) - (X * Z - Z * X) * Xᴴ = 0 := by
    apply flat.injective
    rw [map_zero,← norm_eq_zero]
    nlinarith
  have hy := adtrace X Z (X*Z-Z*X)
  rw [he'] at hy
  exact trace_pos hh (hy.trans (by simp))

end Torus
end
end FromAxioms.SphereCartan
