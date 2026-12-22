import math.WilsonResampling
import math.WilsonClustering

/-!
# Conditional averages over independent slabs

Take a positive density on configurations of links and a family of disjoint
sets of links, the slabs. Suppose the conditional average over each slab
depends only on the links in a common wall outside all slabs. An ordered
matrix product with one factor per slab can then be averaged one factor at a
time. If every averaged entry is at most c, a product of T factors has mean at
most (J c)^T, where J is the matrix size. Nothing is assumed about the coupling.

Three further facts are used for Wilson's action. A unitary representation has
an orthogonal real form with the same normalized trace. Clustering at small
coupling holds with any set of links frozen at arbitrary values, with the same
constants. A central element that moves a slab without changing the density
forces the conditional mean of a single link matrix to vanish.

The reduction of a Wilson loop to correlations in slabs is the comparison of
Durhuus and Fröhlich between a gauge theory and a spin model in one dimension less.
-/

set_option autoImplicit false

namespace Theory.WilsonSlabs
open Set MeasureTheory WilsonResampling
noncomputable section

/-! ## Observables and their supports -/

section
variable {I G : Type} [TopologicalSpace G]

theorem uses_mul {A : Set I} {f g : C(I → G,ℝ)} (hf : Uses A f) (hg : Uses A g) :
    Uses A (f*g) := fun x y e => by
  simp only [ContinuousMap.mul_apply,hf x y e,hg x y e]

theorem uses_sum {A : Set I} {ι : Type} (s : Finset ι) {f : ι → C(I → G,ℝ)}
    (h : ∀ i ∈ s, Uses A (f i)) : Uses A (∑ i ∈ s, f i) := fun x y e => by
  simp only [ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi x y e

theorem uses_inter {A B : Set I} {f : C(I → G,ℝ)} (a : Uses A f) (b : Uses B f) :
    Uses (A ∩ B) f := by
  classical
  intro x y e
  let w := fun i => if i ∈ A then x i else y i
  have u : EqOn x w A := fun i hi => (if_pos hi).symm
  have v : EqOn w y B := by
    intro i hi
    by_cases h : i ∈ A
    · exact (if_pos h).trans (e ⟨h,hi⟩)
    exact if_neg h
  exact (a x w u).trans (b w y v)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The product of the first n matrices, in increasing order. -/
def ordered {R : Type} [Semiring R] (K : ℕ → Matrix J J R) : ℕ → Matrix J J R
  | 0 => 1
  | n+1 => ordered K n * K n

theorem ordered_uses {A : Set I} {K : ℕ → Matrix J J C(I → G,ℝ)} (n : ℕ)
    (h : ∀ m < n, ∀ i j, Uses A (K m i j)) (i j : J) : Uses A (ordered K n i j) := by
  induction n generalizing i j with
  | zero =>
    intro x y _
    simp only [ordered,Matrix.one_apply]
    split <;> rfl
  | succ n ih =>
    simp only [ordered,Matrix.mul_apply]
    exact uses_sum _ fun k _ => uses_mul (ih (fun m hm => h m (hm.trans n.lt_succ_self)) i k)
      (h n n.lt_succ_self k j)

theorem ordered_bound {K : ℕ → Matrix J J C(I → G,ℝ)} {c : ℝ} (n : ℕ)
    (h : ∀ m < n, ∀ i j x, |K m i j x| ≤ c) (i j : J) (x : I → G) :
    |ordered K n i j x| ≤ ((Fintype.card J : ℝ) * c)^n := by
  induction n generalizing i j with
  | zero =>
    simp only [ordered,Matrix.one_apply,pow_zero]
    split <;> simp
  | succ n ih =>
    have r (k : J) := ih (fun m hm => h m (hm.trans n.lt_succ_self)) i k
    have q (k : J) : |ordered K n i k x * K n k j x| ≤ ((Fintype.card J : ℝ) * c)^n * c := by
      rw [abs_mul]
      exact mul_le_mul (r k) (h n n.lt_succ_self k j x) (abs_nonneg _) ((abs_nonneg _).trans (r k))
    simp only [ordered,Matrix.mul_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => q k).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ]
    ring

theorem ordered_kronecker {R : Type} [CommSemiring R] {J' : Type} [Fintype J'] [DecidableEq J']
    (K : ℕ → Matrix J J R) (M : ℕ → Matrix J' J' R) (n : ℕ) :
    ordered (fun m => Matrix.kronecker (K m) (M m)) n =
      Matrix.kronecker (ordered K n) (ordered M n) := by
  induction n with
  | zero => exact Matrix.one_kronecker_one.symm
  | succ n ih =>
    simp only [ordered,ih]
    exact (Matrix.mul_kronecker_mul _ _ _ _).symm

end

/-! ## Averaging one slab at a time -/

section
variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

include hd in
theorem mean_abs {f : C(I → G,ℝ)} {M : ℝ} (h : ∀ x, |f x| ≤ M) : |mean μ D f| ≤ M := by
  have p : 0 < ∫ x, D x ∂μ := by
    have i : Integrable D μ :=
      D.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply (integral_pos_iff_support_of_nonneg (fun x => (hd x).le) i).mpr
    rw [show Function.support D = univ from eq_univ_of_forall (fun x => (hd x).ne'),measure_univ]
    exact one_pos
  have i (u : C(I → G,ℝ)) : Integrable u μ :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change |(∫ x, (D*f) x ∂μ) / (∫ x, D x ∂μ)| ≤ M
  rw [abs_div,abs_of_pos p,div_le_iff₀ p,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (i (D*f)).norm ((i D).const_mul M) fun x => ?_)
  change ‖D x * f x‖ ≤ M * D x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hd x),mul_comm]
  exact mul_le_mul_of_nonneg_right (h x) (hd x).le

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Replace every factor by its conditional average. The slabs are pairwise
disjoint, and the averages depend only on the wall B. -/
theorem average_slabs {A : ℕ → Set I} {B : Set I} {K : ℕ → Matrix J J C(I → G,ℝ)} {T : ℕ}
    (apart : ∀ m < T, ∀ n < T, m ≠ n → Disjoint (A m) (A n))
    (out : ∀ n < T, Disjoint B (A n))
    (own : ∀ n < T, ∀ i j, Uses (A n) (K n i j))
    (wall : ∀ n < T, ∀ i j, Uses B (resample μ D hd (A n) (K n i j)))
    (n : ℕ) (hn : n ≤ T) (i j : J) (S : C(I → G,ℝ)) (hS : Uses B S) :
    mean μ D (ordered K n i j * S) =
      mean μ D (ordered (fun m => (K m).map (resample μ D hd (A m))) n i j * S) := by
  induction n generalizing i j S with
  | zero => rfl
  | succ n ih =>
    have hT : n < T := hn
    let Q := fun m => (K m).map (resample μ D hd (A m))
    simp only [ordered,Matrix.mul_apply,Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hg : Uses (A n)ᶜ (ordered K n i k * S) := by
      refine uses_mul (ordered_uses n (fun m hm i j => ?_) i k) ?_
      · exact (own m (hm.trans hT) i j).mono
          (subset_compl_iff_disjoint_right.mpr (apart m (hm.trans hT) n hT hm.ne))
      exact hS.mono (subset_compl_iff_disjoint_right.mpr (out n hT))
    calc
      mean μ D (ordered K n i k * K n k j * S)
        = mean μ D (K n k j * (ordered K n i k * S)) := by congr 1; ring
      _ = mean μ D (resample μ D hd (A n) (K n k j * (ordered K n i k * S))) :=
          (mean_resample μ D hd (A n) _).symm
      _ = mean μ D (resample μ D hd (A n) (K n k j) * (ordered K n i k * S)) := by
          rw [resample_product μ D hd (A n) _ hg]
      _ = mean μ D (ordered K n i k * (resample μ D hd (A n) (K n k j) * S)) := by congr 1; ring
      _ = mean μ D (ordered Q n i k * (resample μ D hd (A n) (K n k j) * S)) :=
          ih hT.le i k _ (uses_mul (wall n hT k j) hS)
      _ = mean μ D (ordered Q n i k * Q n k j * S) :=
          congrArg (mean μ D) (mul_assoc _ _ _).symm

/-- A uniform bound c on the averaged entries costs one factor per slab. -/
theorem product_bound {A : ℕ → Set I} {B : Set I} {K : ℕ → Matrix J J C(I → G,ℝ)} {T : ℕ}
    (apart : ∀ m < T, ∀ n < T, m ≠ n → Disjoint (A m) (A n))
    (out : ∀ n < T, Disjoint B (A n))
    (own : ∀ n < T, ∀ i j, Uses (A n) (K n i j))
    (wall : ∀ n < T, ∀ i j, Uses B (resample μ D hd (A n) (K n i j)))
    {c : ℝ} (small : ∀ n < T, ∀ i j x, |resample μ D hd (A n) (K n i j) x| ≤ c)
    {S : Matrix J J C(I → G,ℝ)} (hS : ∀ i j, Uses B (S i j)) (one : ∀ i j x, |S i j x| ≤ 1) :
    |mean μ D (∑ i, ∑ j, ordered K T i j * S i j)| ≤
      (Fintype.card J : ℝ)^2 * ((Fintype.card J : ℝ) * c)^T := by
  have b (i j : J) : |mean μ D (ordered K T i j * S i j)| ≤ ((Fintype.card J : ℝ) * c)^T := by
    rw [average_slabs μ D hd apart out own wall T le_rfl i j _ (hS i j)]
    refine mean_abs μ D hd fun x => ?_
    rw [ContinuousMap.mul_apply,abs_mul]
    have r := ordered_bound T small i j x
    exact (mul_le_of_le_one_right (abs_nonneg _) (one i j x)).trans r
  simp only [map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => b i j)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end

/-! ## The orthogonal real form of a unitary representation -/

section
variable {G : Type} [Group G] [TopologicalSpace G]

/-- A continuous orthogonal representation. -/
structure RealColour (G n : Type) [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n] where
  ρ : G →* Matrix n n ℝ
  cont : Continuous ρ
  orth : ∀ g, ρ g⁻¹ = (ρ g).transpose

namespace RealColour
variable {n : Type} [Fintype n] [DecidableEq n] (σ : RealColour G n)

theorem entry_le (g : G) (i j : n) : |σ.ρ g i j| ≤ 1 := by
  have h : σ.ρ g * (σ.ρ g).transpose = 1 := by rw [← σ.orth,← map_mul,mul_inv_cancel,map_one]
  have e : ∑ k, σ.ρ g i k * σ.ρ g i k = 1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] using
      congrFun (congrFun h i) i
  have s : σ.ρ g i j * σ.ρ g i j ≤ 1 :=
    (Finset.single_le_sum (f := fun k => σ.ρ g i k * σ.ρ g i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq e
  exact abs_le_one_iff_mul_self_le_one.mpr s

/-- One matrix entry of the variable on link e. -/
def entry {I : Type} (e : I) (i j : n) : C(I → G,ℝ) :=
  ⟨fun x => σ.ρ (x e) i j,
    (continuous_apply j).comp ((continuous_apply i).comp (σ.cont.comp (continuous_apply e)))⟩

theorem entry_uses {I : Type} {A : Set I} {e : I} (h : e ∈ A) (i j : n) :
    Uses A (σ.entry e i j) := fun x y w => by
  change σ.ρ (x e) i j = σ.ρ (y e) i j
  rw [w h]

theorem trace_loop (a c b d : G) :
    (σ.ρ (a * c * b⁻¹ * d⁻¹)).trace =
      ∑ p : n × n, ∑ q : n × n, (σ.ρ a p.1 q.1 * σ.ρ b p.2 q.2) * (σ.ρ c q.1 q.2 * σ.ρ d p.1 p.2) := by
  simp only [map_mul,σ.orth,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring

end RealColour

variable {N : Type} [Fintype N] [DecidableEq N]

/-- Write a complex matrix on the real and imaginary parts of a vector. -/
def realify : Matrix N N ℂ →+* Matrix (N ⊕ N) (N ⊕ N) ℝ where
  toFun A := Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)
  map_one' := by
    rw [← Matrix.fromBlocks_one]
    refine Matrix.fromBlocks_inj.mpr ⟨?_,?_,?_,?_⟩ <;> (ext i j; by_cases h : i = j <;> simp [Matrix.one_apply,h])
  map_mul' A B := by
    rw [Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.mpr ⟨?_,?_,?_,?_⟩ <;>
    · ext i j
      simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,Matrix.neg_apply,Complex.re_sum,
        Complex.im_sum,Complex.mul_re,Complex.mul_im,← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
  map_zero' := by
    rw [← Matrix.fromBlocks_zero]
    refine Matrix.fromBlocks_inj.mpr ⟨?_,?_,?_,?_⟩ <;> (ext i j; simp)
  map_add' A B := by
    rw [Matrix.fromBlocks_add]
    refine Matrix.fromBlocks_inj.mpr ⟨?_,?_,?_,?_⟩ <;> (ext i j; simp [add_comm])

theorem realify_star (A : Matrix N N ℂ) :
    realify A.conjTranspose = (realify A).transpose := by
  change Matrix.fromBlocks _ _ _ _ = (Matrix.fromBlocks _ _ _ _).transpose
  rw [Matrix.fromBlocks_transpose]
  refine Matrix.fromBlocks_inj.mpr ⟨?_,?_,?_,?_⟩ <;> (ext i j; simp)

theorem realify_trace (A : Matrix N N ℂ) : (realify A).trace = 2 * A.trace.re := by
  change (Matrix.fromBlocks _ _ _ _).trace = _
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂,Matrix.map_apply,Complex.re_sum]
  ring

theorem realify_cont : Continuous (realify : Matrix N N ℂ → Matrix (N ⊕ N) (N ⊕ N) ℝ) := by
  change Continuous fun A : Matrix N N ℂ => Matrix.fromBlocks (A.map Complex.re)
    (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)
  have r : Continuous fun A : Matrix N N ℂ => A.map Complex.re :=
    continuous_id.matrix_map Complex.continuous_re
  have s : Continuous fun A : Matrix N N ℂ => A.map Complex.im :=
    continuous_id.matrix_map Complex.continuous_im
  exact r.matrix_fromBlocks s.neg s r

/-- The real form of a unitary colour representation. -/
def real (R : WilsonTransfer.Colour G N) : RealColour G (N ⊕ N) where
  ρ := (realify : Matrix N N ℂ →+* _).toMonoidHom.comp R.ρ
  cont := realify_cont.comp R.cont
  orth g := by
    change realify (R.ρ g⁻¹) = (realify (R.ρ g)).transpose
    rw [R.unitary,realify_star]

theorem real_trace (R : WilsonTransfer.Colour G N) (g : G) :
    R.trace g = ((real R).ρ g).trace / (2 * (Fintype.card N : ℝ)) := by
  change _ = (realify (R.ρ g)).trace / _
  rw [realify_trace,mul_div_mul_left _ _ (two_ne_zero)]
  rfl

theorem real_unit (R : WilsonTransfer.Colour G N) {z : G} (h : IsUnit (1 - R.ρ z)) :
    IsUnit (1 - (real R).ρ z) := by
  have e := h.map (realify : Matrix N N ℂ →+* Matrix (N ⊕ N) (N ⊕ N) ℝ)
  rw [map_sub,map_one] at e
  exact e

end

/-! ## A central symmetry of one slab -/

section
variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)
variable {n : Type} [Fintype n] [DecidableEq n]

/-- If multiplying a slab by z preserves the density and σ(z) has no fixed vector,
the conditional mean of a link matrix in the slab is zero. -/
theorem centre_zero (σ : RealColour G n) {S : Set I} {z : G}
    (inv : ∀ x, D (mask S (fun _ => z) * x) = D x) (u : IsUnit (1 - σ.ρ z))
    {e : I} (he : e ∈ S) (i j : n) (x : I → G) :
    resample μ D hd S (σ.entry e i j) x = 0 := by
  let m : n → ℝ := fun k => prior μ S (D * σ.entry e k j) x
  let c : I → G := fun _ => z
  have ce (w : I → G) : (mask S w * x) e = w e * x e := by simp [mask,he]
  have im (k : n) : Integrable (fun w => D (mask S w * x) * σ.ρ (w e * x e) k j) μ := by
    have h : Continuous fun w : I → G => (D * σ.entry e k j) (mask S w * x) :=
      (D * σ.entry e k j).continuous.comp ((mask_continuous S).mul continuous_const)
    refine (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Filter.Eventually.of_forall fun w => ?_)
    change D _ * σ.ρ ((mask S w * x) e) k j = _
    rw [ce]
  have me (k : n) : m k = ∫ w, D (mask S w * x) * σ.ρ (w e * x e) k j ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    change D _ * σ.ρ ((mask S w * x) e) k j = _
    rw [ce]
  have step (k : n) : m k = ∑ l, σ.ρ z k l * m l := by
    rw [me,← integral_mul_left_eq_self (μ := μ) _ c]
    have r (w : I → G) : D (mask S (c*w) * x) * σ.ρ ((c*w) e * x e) k j =
        ∑ l, σ.ρ z k l * (D (mask S w * x) * σ.ρ (w e * x e) l j) := by
      rw [mask_mul,mul_assoc,inv]
      change _ * σ.ρ (z * w e * x e) k j = _
      rw [mul_assoc z,σ.ρ.map_mul,Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [r]
    rw [integral_finsetSum _ fun l _ => (im l).const_mul _]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul,me]
  have z0 : (1 - σ.ρ z).mulVec m = 0 := by
    ext k
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.zero_apply,sub_eq_zero]
    exact step k
  obtain ⟨v,hv⟩ := u
  have m0 : m = 0 := by
    have h := congrArg (fun y => (↑v⁻¹ : Matrix n n ℝ).mulVec y) z0
    simpa only [← hv,Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] using h
  rw [resample_apply]
  change m i / _ = 0
  rw [m0,Pi.zero_apply,zero_div]

end

/-! ## Clustering with frozen links -/

section
variable {I G P : Type} [DecidableEq I] [Fintype I] [Fintype P] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
open WilsonLocal

/-- The weight of a small action as a continuous function. -/
def full (A : Action I G P) : C(I → G,ℝ) := ⟨A.weight Finset.univ,A.cont _⟩

omit [Fintype I] [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem full_pos (A : Action I G P) (x : I → G) : 0 < full A x := Real.exp_pos _

/-- Update the links in S and keep the background x on all others. The
new action is as small and as local as the old one. -/
def freeze (A : Action I G P) (S : Set I) (x : I → G) : Action I G P where
  links := A.links
  four := A.four
  six := A.six
  energy p := ⟨fun z => A.energy p (mask S z * x),
    (A.energy p).continuous.comp ((mask_continuous S).mul continuous_const)⟩
  localize p z w h := A.localize p _ _ fun i hi => by
    simp only [Pi.mul_apply,mask,h i hi]
  small p z := A.small p _

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [Nonempty I]

/-- The estimate of `Action.cluster` for the conditional average over any set of
links S, uniformly in the frozen values of all other links. -/
theorem frozen_cluster (A : Action I G P) (S : Set I) (x : I → G) (d : I → ℕ)
    (slow : ∀ p i, i ∈ A.links p → ∀ j ∈ A.links p, d i ≤ d j + 1)
    (F f : C(I → G,ℝ)) {M B : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ M) (hf : ∀ x, |f x| ≤ B)
    (left : ∀ i, d i ≠ 0 → ∀ x y, Apart i x y → F x = F y)
    (s : Finset I) (right : ∀ i ∉ s, ∀ x y, Apart i x y → f x = f y)
    (r : ℕ) (far : ∀ i ∈ s, r ≤ d i) :
    |resample μ (full A) (full_pos A) S (F*f) x -
      resample μ (full A) (full_pos A) S F x * resample μ (full A) (full_pos A) S f x| ≤
      8 * M * B * s.card * (1/2 : ℝ)^r := by
  let q (u : C(I → G,ℝ)) : C(I → G,ℝ) := ⟨fun z => u (mask S z * x),
    u.continuous.comp ((mask_continuous S).mul continuous_const)⟩
  have w {i : I} {y z : I → G} (h : Apart i y z) : Apart i (mask S y * x) (mask S z * x) := by
    intro j hj
    simp only [Pi.mul_apply,mask,h j hj]
  exact (freeze A S x).cluster μ d slow (q F) (q f) hm hb (fun z => hF _) (fun z => hf _)
    (fun i hi y z h => left i hi _ _ (w h)) s (fun i hi y z h => right i hi _ _ (w h)) r far

end

end
end Theory.WilsonSlabs
