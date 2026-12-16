import FromAxioms.QuantumChannels

/-!
# Exact quantum error correction

Use an isometric encoding V and arbitrary errors Eᵢ. We allow singular
error Gram matrices. In the construction, the syndrome vector for Eᵢ is
the image of a single fixed encoded basis vector under Eᵢ. Equality of
Gram matrices then gives a simultaneous decoding isometry.

Knill and Laflamme, arXiv:quant-ph/9604034.
-/

namespace FromAxioms.QuantumCode
noncomputable section
open Matrix QuantumChannels
open scoped ComplexOrder Kronecker
variable {n m k ι : Type*} [Fintype n] [Fintype m] [Fintype k] [Fintype ι]
  [DecidableEq n] [DecidableEq m] [DecidableEq k]

/-! A rectangular version of the column argument in YukawaSpectrum. -/
private abbrev Vec (n : Type*) := EuclideanSpace ℂ n
open scoped InnerProductSpace

omit [DecidableEq n] [DecidableEq m] in
private theorem extend {A B : Vec m →ₗ[ℂ] Vec n} (h : ∀ x, ‖A x‖ = ‖B x‖) :
    ∃ U : Vec n →ₗᵢ[ℂ] Vec n, ∀ x, U (A x) = B x := by
  obtain ⟨T,hT⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.surjective_rangeRestrict)
  have hr (y : LinearMap.range A) : A (T y) = y :=
    congrArg Subtype.val (DFunLike.congr_fun hT y)
  let u : LinearMap.range A →ₗᵢ[ℂ] Vec n :=
    { toLinearMap := B.comp T
      norm_map' := fun y => by
        change ‖B (T y)‖ = _
        rw [← h,hr]
        rfl }
  refine ⟨u.extend,fun x => ?_⟩
  refine (u.extend_apply (A.rangeRestrict x)).trans ?_
  change B (T (A.rangeRestrict x)) = B x
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero,← h,map_sub,hr]
  simp

omit [Fintype n] [DecidableEq n] in
private theorem comp (A : Matrix n m ℂ) (B : Matrix m k ℂ) (v : Vec k) :
    toEuclideanLin (A*B) v = toEuclideanLin A (toEuclideanLin B v) := by
  unfold toEuclideanLin
  rw [toLpLin_apply,toLpLin_apply,toLpLin_apply,
    WithLp.ofLp_toLp,mulVec_mulVec]

private theorem unitary_matrix (U : Vec n →ₗᵢ[ℂ] Vec n) :
    let M := (toEuclideanLin.symm U.toLinearMap : Matrix n n ℂ)
    Mᴴ * M = 1 := by
  intro M
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro v
  rw [comp,toEuclideanLin_conjTranspose_eq_adjoint,show toEuclideanLin M = U.toLinearMap
    from LinearEquiv.apply_symm_apply ..]
  apply ext_inner_left ℂ
  intro w
  rw [LinearMap.adjoint_inner_right,toEuclideanLin,toLpLin_apply,one_mulVec,WithLp.toLp_ofLp]
  exact U.inner_map_map w v

theorem gram {A B : Matrix n m ℂ} (h : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * A = B := by
  have he (x : Vec m) : ‖toEuclideanLin A x‖ = ‖toEuclideanLin B x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint,← toEuclideanLin_conjTranspose_eq_adjoint,
      ← comp,← comp,h]
  obtain ⟨u,hu⟩ := extend he
  refine ⟨_,unitary_matrix u,toEuclideanLin.injective (LinearMap.ext fun x => ?_)⟩
  rw [comp,LinearEquiv.apply_symm_apply]
  exact hu x


/-- Append a fixed register. -/
def append (q : k) : Matrix (n × k) n ℂ :=
  Matrix.of fun i j => if (j,q) = i then 1 else 0

theorem append_isometry (q : k) :
    (append q : Matrix (n × k) n ℂ)ᴴ * append (n := n) q = 1 := by
  ext i j
  simp [mul_apply,append,one_apply,eq_comm]

/-- Split the isometry into Kraus operators, indexed by syndrome. -/
def block (D : Matrix (m × k) n ℂ) (j : m) : Matrix k n ℂ :=
  D.submatrix (Prod.mk j) id

omit [Fintype n] [DecidableEq m] [DecidableEq k] in
theorem complete {D : Matrix (m × k) n ℂ} (h : Dᴴ * D = 1) :
    ∑ j, (block D j)ᴴ * block D j = 1 := by
  rw [← h]
  ext a b
  simp [Matrix.sum_apply,mul_apply,block,Fintype.sum_prod_type]

def pack (A : ι → Matrix n k ℂ) : Matrix n (ι × k) ℂ :=
  Matrix.of fun a b => A b.1 a b.2

def ScalarBlocks (A : ι → Matrix n k ℂ) : Prop :=
  ∀ i j, ∃ c : ℂ, (A i)ᴴ * A j = c • (1 : Matrix k k ℂ)

theorem split [Nonempty k] [DecidableEq ι] {A : ι → Matrix n k ℂ}
    (h : ScalarBlocks A) :
    ∃ D : Matrix (n × k) n ℂ, Dᴴ * D = 1 ∧
      ∀ i j, ∃ c : ℂ, block D j * A i = c • (1 : Matrix k k ℂ) := by
  obtain ⟨q⟩ := ‹Nonempty k›
  let S : Matrix n ι ℂ := Matrix.of fun a i => A i a q
  let J : Matrix (n × k) n ℂ := append q
  have hj : Jᴴ * J = 1 := append_isometry q
  have he : (J * pack A)ᴴ * (J * pack A) =
      (S ⊗ₖ (1 : Matrix k k ℂ))ᴴ * (S ⊗ₖ (1 : Matrix k k ℂ)) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,hj,Matrix.one_mul,
      conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul]
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [kronecker_apply]
    change ((A i)ᴴ * A j) a b = ((A i)ᴴ * A j) q q * (1 : Matrix k k ℂ) a b
    obtain ⟨c,hc⟩ := h i j
    simp [hc]
  obtain ⟨U,hu,hU⟩ := gram he
  refine ⟨U*J,?_,fun i j => ⟨S j i,?_⟩⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,hj]
  · rw [← Matrix.mul_assoc] at hU
    ext a b
    exact congrArg (fun M : Matrix (n × k) (ι × k) ℂ => M (j,a) (i,b)) hU

end
end FromAxioms.QuantumCode

/-! ## Necessity and sufficiency of the compression criterion -/

namespace FromAxioms.QuantumCode
noncomputable section
open Matrix QuantumChannels
open scoped ComplexOrder Kronecker
variable {n m k ι : Type*} [Fintype n] [Fintype m] [Fintype k] [Fintype ι]
  [DecidableEq n] [DecidableEq m] [DecidableEq k]

private theorem sum_sq {f : ι → ℂ} (h : ∑ i, f i * star (f i) = 0) (i : ι) :
    f i = 0 := by
  have he : ∑ i, Complex.normSq (f i) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    simpa only [Complex.star_def,Complex.mul_conj] using h
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (f j))).mp he i (Finset.mem_univ i))

/-- Any Kraus decomposition of a multiple of the identity channel has
only scalar operators. Compare matrix units, including the coherences. -/
theorem scalar_kraus [Nonempty k] (W : ι → Matrix k k ℂ) {c : ℂ}
    (h : ∀ ρ, evolve W ρ = c • ρ) (i : ι) : ∃ z : ℂ, W i = z • (1 : Matrix k k ℂ) := by
  have he (a b x y : k) :
      ∑ j, W j a x * star (W j b y) = if x = a ∧ y = b then c else 0 := by
    have hh := congrArg (fun M : Matrix k k ℂ => M a b) (h (single x y 1))
    simpa [evolve,Matrix.sum_apply,mul_apply,single_apply,ite_and,eq_comm] using hh
  obtain ⟨q⟩ := ‹Nonempty k›
  refine ⟨W i q q,?_⟩
  ext a b
  by_cases hab : a = b
  · subst b
    simp only [Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one]
    apply sub_eq_zero.mp
    apply sum_sq (f := fun j => W j a a - W j q q) _ i
    simp only [star_sub,sub_mul,mul_sub,Finset.sum_sub_distrib,he,if_true,and_self,sub_self]
  · simp only [Matrix.smul_apply,one_apply_ne hab,smul_zero]
    apply sum_sq (f := fun j => W j a b) _ i
    rw [he,if_neg (by simp [Ne.symm hab])]

theorem scalar_evolve {W : ι → Matrix k k ℂ} (h : ∀ i, ∃ z : ℂ, W i = z • (1 : Matrix k k ℂ)) :
    ∃ c : ℂ, ∀ ρ, evolve W ρ = c • ρ := by
  choose z hz using h
  refine ⟨∑ i, star (z i) * z i, fun ρ => ?_⟩
  simp only [evolve,hz,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Finset.sum_smul,mul_smul]


/-- The linear map of a finite operator sum. -/
def operation (K : ι → Matrix m n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := evolve K
  map_add' := by
    intro x y
    simp only [evolve,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro z x
    simp only [evolve,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

omit [Fintype m] [DecidableEq n] [DecidableEq m] in
theorem amplified (K : ι → Matrix m n ℂ) {r : Type*} [Fintype r] [DecidableEq r]
    (X : Matrix (r × n) (r × n) ℂ) :
    amplify (operation K) X = evolve (fun i => (1 : Matrix r r ℂ) ⊗ₖ K i) X := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change evolve K _ b d = _
  simp [evolve,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,one_apply,
    conjTranspose_apply,apply_ite]

omit [DecidableEq m] in
theorem channel {K : ι → Matrix m n ℂ} (h : ∑ i, (K i)ᴴ * K i = 1) :
    IsChannel (operation K) := by
  constructor
  · intro r _ X hx
    classical
    rw [amplified]
    exact evolve_pos _ hx
  · intro ρ
    change (evolve K ρ).trace = _
    rw [evolve,trace_sum]
    calc
      _ = ∑ i, ((K i)ᴴ * K i * ρ).trace :=
        Finset.sum_congr rfl fun i _ => trace_mul_cycle _ _ _
      _ = ρ.trace := by rw [← trace_sum,← Matrix.sum_mul,h,Matrix.one_mul]

omit [Fintype m] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
theorem composition (K : ι → Matrix m n ℂ) (A : Matrix n k ℂ) (ρ : Matrix k k ℂ) :
    operation K (A * ρ * Aᴴ) = evolve (fun i => K i * A) ρ := by
  change evolve K _ = _
  simp only [evolve,conjTranspose_mul,Matrix.mul_assoc]


end
end FromAxioms.QuantumCode

/-! ## A simultaneous channel, independent of the error -/

namespace FromAxioms.QuantumCode
noncomputable section
open Matrix QuantumChannels
open scoped ComplexOrder Kronecker
variable {n m k ι : Type*} [Fintype n] [Fintype m] [Fintype k] [Fintype ι]
  [DecidableEq n] [DecidableEq m] [DecidableEq k]

abbrev Decoder (n k : Type*) := Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ

/-- A branch need not preserve trace. Its probability on a normalized input
is the scalar c by trace preservation of the recovery channel. -/
def Restores (R : Decoder n k) (A : Matrix n k ℂ) : Prop :=
  ∃ c : ℂ, ∀ ρ : Matrix k k ℂ, R (A * ρ * Aᴴ) = c • ρ

def Correctable (A : ι → Matrix n k ℂ) : Prop :=
  ∃ R : Decoder n k, IsChannel R ∧ ∀ i, Restores R (A i)

omit [DecidableEq n] [DecidableEq m] in
theorem restores_iff [Nonempty k] (K : m → Matrix k n ℂ) (A : Matrix n k ℂ) :
    Restores (operation K) A ↔ ∀ j, ∃ z : ℂ, K j * A = z • (1 : Matrix k k ℂ) := by
  simp only [Restores,composition]
  exact ⟨fun ⟨_,h⟩ => scalar_kraus _ h, fun h => scalar_evolve h⟩

omit [DecidableEq m] in
theorem overlap {K : m → Matrix k n ℂ} (hk : ∑ j, (K j)ᴴ * K j = 1)
    {A B : Matrix n k ℂ} (ha : ∀ j, ∃ z : ℂ, K j * A = z • (1 : Matrix k k ℂ))
    (hb : ∀ j, ∃ z : ℂ, K j * B = z • (1 : Matrix k k ℂ)) :
    ∃ z : ℂ, Aᴴ * B = z • (1 : Matrix k k ℂ) := by
  choose a he using ha
  choose b hf using hb
  refine ⟨∑ j, star (a j) * b j,?_⟩
  calc
    _ = Aᴴ * (∑ j, (K j)ᴴ * K j) * B := by rw [hk,Matrix.mul_one]
    _ = ∑ j, (K j * A)ᴴ * (K j * B) := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      simp only [he,hf,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,
        Matrix.one_mul,Finset.sum_smul,mul_smul]

theorem exact_iff [Nonempty k] (A : ι → Matrix n k ℂ) :
    Correctable A ↔ ScalarBlocks A := by
  classical
  constructor
  · rintro ⟨R,hR,h⟩
    obtain ⟨K,hk,he⟩ := hR.kraus
    have hh : R = operation K := LinearMap.ext he
    rw [hh] at h
    exact fun i j => overlap hk ((restores_iff K _).mp (h i)) ((restores_iff K _).mp (h j))
  · intro hs
    obtain ⟨D,hd,h⟩ := split hs
    exact ⟨operation (block D),channel (complete hd),fun i => (restores_iff _ _).mpr (h i)⟩

omit [DecidableEq n] in
/-- P = V V† is the orthogonal projector onto the encoded register. -/
theorem projection {V : Matrix n k ℂ} (hv : Vᴴ * V = 1) :
    (V * Vᴴ)ᴴ = V * Vᴴ ∧ V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
  simp [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hv]

/-- Knill–Laflamme, with a physical recovery channel returning the
original logical register. -/
theorem knill_laflamme [Nonempty k] {V : Matrix n k ℂ} (hv : Vᴴ * V = 1)
    (E : ι → Matrix n n ℂ) :
    let P := V * Vᴴ
    Correctable (fun i => E i * V) ↔
      ∀ i j, ∃ c : ℂ, P * (E i)ᴴ * E j * P = c • P := by
  dsimp only
  rw [exact_iff]
  constructor
  · intro h i j
    obtain ⟨c,hc⟩ := h i j
    refine ⟨c,?_⟩
    have he := congrArg (fun X => V * X * Vᴴ) hc
    simpa only [conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.mul_assoc] using he
  · intro h i j
    obtain ⟨c,hc⟩ := h i j
    refine ⟨c,?_⟩
    have he := congrArg (fun X => Vᴴ * X * V) hc
    simpa only [conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,Matrix.mul_one] using he


theorem restores_sum [Nonempty k] {R : Decoder n k} (hR : IsChannel R)
    (A : ι → Matrix n k ℂ) (h : ∀ i, Restores R (A i)) (v : ι → ℂ) :
    Restores R (∑ i, v i • A i) := by
  obtain ⟨K,_,he⟩ := hR.kraus
  have hh : R = operation K := LinearMap.ext he
  rw [hh] at h ⊢
  apply (restores_iff _ _).mpr
  intro j
  choose z hz using fun i => (restores_iff K _).mp (h i) j
  refine ⟨∑ i, v i * z i,?_⟩
  simp only [Matrix.mul_sum,Matrix.mul_smul,hz,Finset.sum_smul,mul_smul]

omit [DecidableEq n] in
/-- The branch probabilities sum to one for trace-preserving noise.
This recovers the full input including all off-diagonal entries. -/
theorem recovery [Nonempty k] {R : Decoder n k} (hR : IsChannel R)
    {A : ι → Matrix n k ℂ} (h : ∀ i, Restores R (A i))
    (ht : ∑ i, (A i)ᴴ * A i = 1) (ρ : Matrix k k ℂ) :
    R (evolve A ρ) = ρ := by
  choose c hc using h
  have he (σ : Matrix k k ℂ) : R (evolve A σ) = (∑ i, c i) • σ := by
    simp only [evolve,map_sum,hc,Finset.sum_smul]
  obtain ⟨q⟩ := ‹Nonempty k›
  have hh := congrArg Matrix.trace (he (single q q 1))
  rw [hR.tp,show evolve A _ = operation A _ from rfl,(channel ht).tp,trace_smul,
    trace_single_eq_same,smul_eq_mul,mul_one] at hh
  rw [he,← hh,one_smul]


end
end FromAxioms.QuantumCode
