import math.WilsonWalls

/-!
# Bounds for the variance of conditional averages

Compare two densities, or delete just the interactions crossing a cut.
This gives an explicit loss of variance, with a constant that can
deteriorate as the number of cut interactions grows.

A separate estimate uses the layers between an insertion and a wall.
A polynomial of the average over even and odd layers bounds the variance
seen at the wall. Only conditional means of the insertion occur in the
result.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
open Real Filter Topology Set MeasureTheory WilsonChebyshev
noncomputable section
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable (D E : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)

def centered (f : C(I → G,ℝ)) := f - mean μ D f • (1 : C(I → G,ℝ))

theorem centered_eq (f : C(I → G,ℝ)) (t : ℝ) :
    mean μ D ((f - t • (1 : C(I → G,ℝ))) * (f - t • (1 : C(I → G,ℝ)))) =
      Form.pair (covariance μ D hd) f f + (t - mean μ D f)^2 := by
  change _ = mean μ D (f*f) - mean μ D f * mean μ D f + _
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    map_sub,map_smul,smul_eq_mul,mean_one μ D hd]
  ring

theorem centered_pair (f : C(I → G,ℝ)) :
    mean μ D (centered μ D f * centered μ D f) = Form.pair (covariance μ D hd) f f := by
  rw [centered,centered_eq μ D hd,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]

theorem square_min (f : C(I → G,ℝ)) (t : ℝ) :
    Form.pair (covariance μ D hd) f f ≤
    mean μ D ((f - t • (1 : C(I → G,ℝ))) * (f - t • (1 : C(I → G,ℝ)))) := by
  rw [centered_eq μ D hd]
  exact le_add_of_nonneg_right (sq_nonneg _)

include hd in
theorem mean_scaled (f : C(I → G,ℝ)) :
    (∫ x, D x ∂μ) * mean μ D f = ∫ x, (D*f) x ∂μ := by
  change (∫ x, D x ∂μ) * ((∫ x, (D*f) x ∂μ)/(∫ x, D x ∂μ)) = _
  exact mul_div_cancel₀ _ (partition_pos μ D hd).ne'

theorem variance_compare {a : ℝ} (l : ∀ x, D x ≤ a * E x) (f : C(I → G,ℝ)) :
    (∫ x, D x ∂μ) * Form.pair (covariance μ D hd) f f ≤
    a * ((∫ x, E x ∂μ) * Form.pair (covariance μ E he) f f) := by
  let g := centered μ E f
  have j : Form.pair (covariance μ D hd) f f ≤ mean μ D (g*g) :=
    square_min μ D hd _ _
  refine (mul_le_mul_of_nonneg_left j (partition_pos μ D hd).le).trans ?_
  rw [← centered_pair μ E he,mean_scaled μ D hd,mean_scaled μ E he,← integral_const_mul]
  refine integral_mono (int_cont μ (D*(g*g))) ((int_cont μ (E*(g*g))).const_mul a) ?_
  intro x
  simp only [ContinuousMap.mul_apply,← mul_assoc a]
  exact mul_le_mul_of_nonneg_right (l x) (mul_self_nonneg _)

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable (D E : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem update_min (A : Set I) (f : C(I → G,ℝ)) {v : C(I → G,ℝ)} (u : Uses Aᶜ v) :
    let p := covariance μ D hd
    let a := resample μ D hd A f
    p.pair (f - a) (f - a) ≤ p.pair (f - v) (f - v) := by
  let p := covariance μ D hd
  let a := resample μ D hd A f
  have h : p.pair a v = p.pair f v := pair_preserved μ D hd A f u
  have j : p.pair a a = p.pair f a := (orthogonal μ D hd A).2 f
  have t := p.nonneg (a-v)
  change p.pair (f-a) (f-a) ≤ p.pair (f-v) (f-v)
  simp only [map_sub,LinearMap.sub_apply,p.symm v a,p.symm a f,p.symm v f,h,j] at t ⊢
  linarith only [t]

theorem update_compare {a : ℝ} (l : ∀ x, D x ≤ a * E x)
    (A : Set I) (f : C(I → G,ℝ)) :
    let v := f - resample μ D hd A f
    let w := f - resample μ E he A f
    (∫ x, D x ∂μ) * Form.pair (covariance μ D hd) v v ≤
      a * ((∫ x, E x ∂μ) * Form.pair (covariance μ E he) w w) := by
  exact (mul_le_mul_of_nonneg_left
    (update_min μ D hd A f (resample_outside μ E he A f))
    (partition_pos μ D hd).le).trans (variance_compare μ D E hd he l _)

theorem loss_compare {a : ℝ} (l : ∀ x, D x ≤ a * E x)
    (A B : Set I) (f : C(I → G,ℝ)) :
    let p := covariance μ D hd
    let q := covariance μ E he
    (∫ x, D x ∂μ) * p.loss (resample μ D hd A) (resample μ D hd B) f ≤
      a * ((∫ x, E x ∂μ) * q.loss (resample μ E he A) (resample μ E he B) f) := by
  simp only [Form.loss,mul_add]
  exact add_le_add (update_compare μ D E hd he l A f)
    (update_compare μ D E hd he l B f)

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable (D E : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- Comparing the densities costs a single density ratio, rather
than the square of the ratio. The normalizations cancel. -/
theorem poincare_compare {a b r t : ℝ}
    (l : ∀ x, D x ≤ a * E x) (u : ∀ x, E x ≤ b * D x)
    (j : t^2 * (a*b) ≤ r^2) (A B : Set I)
    (c : Form.Poincare (covariance μ D hd) (resample μ D hd A) (resample μ D hd B) r) :
    Form.Poincare (covariance μ E he) (resample μ E he A) (resample μ E he B) t := by
  intro f
  let Z := ∫ x, D x ∂μ
  let Y := ∫ x, E x ∂μ
  let p := covariance μ D hd
  let q := covariance μ E he
  let LD := Form.loss p (resample μ D hd A) (resample μ D hd B) f
  let LE := Form.loss q (resample μ E he A) (resample μ E he B) f
  have hZ : 0 < Z := partition_pos μ D hd
  have hY : 0 < Y := partition_pos μ E he
  have bp : 0 < b := by
    have w := lt_of_lt_of_le (he 1) (u 1)
    exact pos_of_mul_pos_left w (hd 1).le
  have ap : 0 < a := pos_of_mul_pos_left ((hd 1).trans_le (l 1)) (he 1).le
  have v : Y * q.pair f f ≤ b * (Z * p.pair f f) := variance_compare μ E D he hd u f
  have w : Z * LD ≤ a * (Y * LE) := loss_compare μ D E hd he l A B f
  change 2 * t^2 * q.pair f f ≤ LE
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos ap bp) hY)
  calc
    _ = (2 * (t^2 * (a*b))) * (Y * q.pair f f) := by ring
    _ ≤ (2*r^2) * (b * (Z * p.pair f f)) := mul_le_mul
      (mul_le_mul_of_nonneg_left j (by norm_num)) v
      (mul_nonneg hY.le (q.nonneg f)) (by positivity)
    _ = b * (Z * (2*r^2 * p.pair f f)) := by ring
    _ ≤ b * (Z * LD) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (c f) hZ.le) bp.le
    _ ≤ b * (a * (Y * LE)) := mul_le_mul_of_nonneg_left w bp.le
    _ = _ := by ring

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable (D E : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem pair_constant (f : C(I → G,ℝ)) (t : ℝ) :
    Form.pair (covariance μ D hd) f (t • (1 : C(I → G,ℝ))) = 0 := by
  change mean μ D (f * (t • (1 : C(I → G,ℝ)))) -
    mean μ D f * mean μ D (t • (1 : C(I → G,ℝ))) = 0
  simp only [mul_smul_comm,mul_one,map_smul,smul_eq_mul,mean_one μ D hd]
  ring

theorem independent (A : Set I) (j : LocalRatio D A A)
    {f v : C(I → G,ℝ)} (u : Uses A f) (w : Uses Aᶜ v) :
    Form.pair (covariance μ D hd) f v = 0 := by
  let a := resample μ D hd A f
  have p := resample_local μ D hd Subset.rfl j u
  have q := resample_outside μ D hd A f
  have c := Uses.intersection p q
  have h : a = a 1 • (1 : C(I → G,ℝ)) := by
    ext x
    rw [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact c x 1 fun _ e => False.elim (e.2 e.1)
  rw [← pair_preserved μ D hd A f w,(covariance μ D hd).symm]
  change Form.pair (covariance μ D hd) v a = _
  rw [h,pair_constant]

/-- Separate sets of variables are independent if the density
factorizes across the cut. Conditional variance on two covering
sets then controls the entire variance. -/
theorem factorized (A B : Set I) (c : Aᶜ ⊆ B) (j : LocalRatio D A A) (f : C(I → G,ℝ)) :
    let p := covariance μ D hd
    p.pair f f ≤ p.loss (resample μ D hd A) (resample μ D hd B) f := by
  let p := covariance μ D hd
  let a := resample μ D hd A f
  let b := resample μ D hd B f
  have t : p.pair b a = 0 := independent μ D hd A j
    (Uses.mono (resample_outside μ D hd B f) (fun i hi => by
      by_contra k
      exact hi (c k))) (resample_outside μ D hd A f)
  have z := p.nonneg (f-a-b)
  change p.pair f f ≤ p.pair (f-a) (f-a) + p.pair (f-b) (f-b)
  simp only [map_sub,LinearMap.sub_apply,p.symm a b,t] at z ⊢
  linarith only [z]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable (D E : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem constant_ratio (A : Set I) : LocalRatio (1 : C(I → G,ℝ)) A A := by
  intro x y _
  exact ⟨1,one_pos,fun z => (one_mul _).symm⟩

theorem product_comparison {a b t : ℝ} (l : ∀ x, 1 ≤ a * E x) (u : ∀ x, E x ≤ b)
    (j : 2*t^2 * (a*b) ≤ 1) (A B : Set I) (c : Aᶜ ⊆ B) :
    Form.Poincare (covariance μ E he) (resample μ E he A) (resample μ E he B) t := by
  have h : ∀ x, 0 < (1 : C(I → G,ℝ)) x := fun _ => one_pos
  apply poincare_compare μ 1 E h he (r := √(1/2)) l
    (fun x => by simpa only [ContinuousMap.one_apply,mul_one] using u x) _ A B
  · intro f
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),show 2*(1/2:ℝ) = 1 by norm_num,one_mul]
    exact factorized μ _ h A B c (constant_ratio A) f
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith

/-- Explicit finite-lattice rate assuming a bounded real action,
with no small-coupling hypothesis. -/
theorem action_comparison {J : Type} [Fintype J] (e : J → C(I → G,ℝ)) {K : ℝ}
    (l : ∀ x, 0 ≤ ∑ j, e j x) (u : ∀ x, ∑ j, e j x ≤ K)
    (A B : Set I) (c : Aᶜ ⊆ B) :
    Form.Poincare (covariance μ (density e) (density_pos e))
      (resample μ (density e) (density_pos e) A)
      (resample μ (density e) (density_pos e) B) (√(exp (-K)/2)) := by
  refine product_comparison μ _ (density_pos e) (a := exp K) (b := 1) ?_ ?_ ?_ A B c
  · intro x
    simp only [density,ContinuousMap.coe_mk,← exp_add]
    exact one_le_exp_iff.mpr (by linarith [u x])
  · intro x
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (l x))
  · rw [Real.sq_sqrt (by positivity),mul_one,show 2 * (exp (-K) / 2) = exp (-K) by ring,
      ← exp_add,neg_add_cancel,exp_zero]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
variable (D E : C(I → G,ℝ)) (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

def costOfUpdate (A : Set I) (f : C(I → G,ℝ)) :=
  let p := covariance μ D hd
  let v := f - resample μ D hd A f
  p.pair v v

theorem update_mono {A B : Set I} (h : A ⊆ B) (f : C(I → G,ℝ)) :
    costOfUpdate μ D hd A f ≤ costOfUpdate μ D hd B f :=
  update_min μ D hd A f (Uses.mono (resample_outside μ D hd B f)
    (compl_subset_compl.mpr h))

include hd in
/-- Delete only interactions across the chosen cut. If the relative
weight of the deleted interactions has range at most exp K, the
conditional variance degrades by at most that factor. -/
theorem comparison_at_cut {S F : Set I} (o : S ⊆ Fᶜ)
    (r : LocalRatio D S (S ∪ F)) {K : ℝ}
    (u : ∀ x, E x ≤ D x) (l : ∀ x, D x ≤ exp K * E x)
    {f : C(I → G,ℝ)} (a : Uses (S ∪ F) f) :
    exp (-K) * costOfUpdate μ E he Fᶜ f ≤ costOfUpdate μ E he S f := by
  have e : resample μ D hd Fᶜ f = resample μ D hd S f := by
    apply restrict_update μ D hd o _ Subset.rfl r a
    intro i hi
    exact hi.1.resolve_right hi.2
  have x : (∫ z, E z ∂μ) * costOfUpdate μ E he Fᶜ f ≤
      1 * ((∫ z, D z ∂μ) * costOfUpdate μ D hd Fᶜ f) :=
    update_compare μ E D he hd (fun z => by simpa only [one_mul] using u z) _ _
  have y : (∫ z, D z ∂μ) * costOfUpdate μ D hd S f ≤
      exp K * ((∫ z, E z ∂μ) * costOfUpdate μ E he S f) :=
    update_compare μ D E hd he l S f
  rw [one_mul,show costOfUpdate μ D hd Fᶜ f = costOfUpdate μ D hd S f by
    simp only [costOfUpdate,e]] at x
  have h := x.trans y
  rw [mul_left_comm (exp K)] at h
  have b := le_of_mul_le_mul_left h (partition_pos μ E he)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact b

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

/-- Keep a face unchanged if it misses S, or if all of its links
are in S or the retained boundary F. -/
def cut (s : J → Set I) (S F : Set I) : Finset J :=
  Finset.univ.filter fun j => (s j ∩ S).Nonempty ∧ ¬ s j ⊆ S ∪ F

def retained (s : J → Set I) (S F : Set I) (e : J → C(I → G,ℝ)) (j : J) :=
  if j ∈ cut s S F then (0 : C(I → G,ℝ)) else e j

theorem cut_ratio (u : ∀ j, Uses (s j) (e j)) (S F : Set I) :
    LocalRatio (density (retained s S F e)) S (S ∪ F) := by
  let z := fun j => if j ∈ cut s S F then (∅ : Set I) else s j
  have b (j : J) : Uses (z j) (retained s S F e j) := by
    by_cases a : j ∈ cut s S F
    · intro x y _
      simp [retained,a]
    · simpa only [z,retained,if_neg a] using u j
  apply density_ratio b
  intro j h
  by_cases i : j ∈ cut s S F
  · simp [z,i] at h
  · simp only [z,if_neg i] at h ⊢
    by_contra k
    exact i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,k⟩)

theorem retained_sum (s : J → Set I) (S F : Set I) (e : J → C(I → G,ℝ)) (x : I → G) :
    (∑ j, retained s S F e j x) + (∑ j ∈ cut s S F, e j x) = ∑ j, e j x := by
  classical
  have a : (∑ j ∈ cut s S F, e j x) = ∑ j, if j ∈ cut s S F then e j x else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [a,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases i : j ∈ cut s S F <;> simp [retained,i]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

theorem cut_loss (u : ∀ j, Uses (s j) (e j)) {S F : Set I} (o : S ⊆ Fᶜ)
    {K : ℝ} (l : ∀ j ∈ cut s S F, ∀ x, 0 ≤ e j x)
    (h : ∀ j ∈ cut s S F, ∀ x, e j x ≤ K) {f : C(I → G,ℝ)} (a : Uses (S ∪ F) f) :
    exp (-((cut s S F).card * K)) * costOfUpdate μ (density e) (density_pos e) Fᶜ f ≤
      costOfUpdate μ (density e) (density_pos e) S f := by
  apply comparison_at_cut μ _ _ (density_pos _) (density_pos _) o (cut_ratio u S F) _ _ a
  · intro x
    have b : 0 ≤ ∑ j ∈ cut s S F, e j x := Finset.sum_nonneg (fun j hj => l j hj x)
    simp only [density,ContinuousMap.coe_mk,exp_le_exp]
    linarith only [retained_sum s S F e x,b]
  · intro x
    have b := Finset.sum_le_card_nsmul (cut s S F) (fun j => e j x) K (fun j hj => h j hj x)
    rw [nsmul_eq_mul] at b
    simp only [density,ContinuousMap.coe_mk,← exp_add,exp_le_exp]
    linarith only [retained_sum s S F e x,b]

theorem projected_cut_loss (u : ∀ j, Uses (s j) (e j)) {A W S F : Set I}
    (b : LocalRatio (density e) A (A ∪ W)) (v : W ⊆ S ∪ F) (o : S ⊆ Fᶜ)
    {K : ℝ} (l : ∀ j ∈ cut s S F, ∀ x, 0 ≤ e j x)
    (h : ∀ j ∈ cut s S F, ∀ x, e j x ≤ K) {y : C(I → G,ℂ)}
    (z : ∀ U V, EqOn U V (A ∪ W) → y U = y V) :
    exp (-((cut s S F).card * K)) *
      wallLoss μ (density e) (density_pos _) A Fᶜ y ≤
      wallLoss μ (density e) (density_pos _) A S y := by
  let R := resample μ (density e) (density_pos _) A
  have r : Uses (S ∪ F) (R (realPart y)) :=
    Uses.mono (wall_projection μ _ _ b (fun U V i => congrArg Complex.re (z U V i))) v
  have j : Uses (S ∪ F) (R (imagPart y)) :=
    Uses.mono (wall_projection μ _ _ b (fun U V i => congrArg Complex.im (z U V i))) v
  rw [wallLoss,wallLoss,mul_add]
  exact add_le_add (cut_loss μ u o l h r) (cut_loss μ u o l h j)

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

def bulk (d : I → ℕ) (n : ℕ) : Set I := {i | n < d i}

/-- Average over links strictly farther than n layers from either
wall. The remaining dependence is on the layer at distance n. -/
def shell (e : J → C(I → G,ℝ)) (d : I → ℕ) (n : ℕ) :=
  resample μ (density e) (density_pos e) (bulk d n)

theorem bulk_ratio (u : ∀ j, Uses (s j) (e j)) (b : Slow d s) (n : ℕ) :
    LocalRatio (density e) (bulk d n) {i | n ≤ d i} := by
  refine density_ratio u ?_
  rintro j ⟨i,hi,hi'⟩ k hk
  change n < d i at hi'
  change n ≤ d k
  exact Nat.le_of_lt_succ (lt_of_lt_of_le hi' (b j i hi k hk))

theorem on_shell (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {n : ℕ} {y : C(I → G,ℝ)} (uy : Uses (bulk d n) y) :
    Uses {i | n ≤ d i} (shell μ e d n y) :=
  resample_local μ _ _ (fun _ h => Nat.le_of_lt h) (bulk_ratio u b n) uy

theorem shell_pair (e : J → C(I → G,ℝ)) {n : ℕ} {x : C(I → G,ℝ)}
    (ux : Uses (inside d 0) x) (y : C(I → G,ℝ)) :
    let p := covariance μ (density e) (density_pos e)
    p.pair x (shell μ e d n y) = p.pair x y := by
  let p := covariance μ (density e) (density_pos e)
  have a : Uses (bulk d n)ᶜ x := by
    apply Uses.mono ux
    intro i hi
    change d i ≤ 0 at hi
    change ¬ n < d i
    omega
  exact (p.symm _ _).trans ((pair_preserved μ _ _ (bulk d n) y a).trans (p.symm _ _))

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

/-- Quadratic cost of one explicitly given polynomial. It depends
on the averaged observable at layer n. -/
def waveCost (e : J → C(I → G,ℝ)) (d : I → ℕ) (n : ℕ) (a : ℝ) (y : C(I → G,ℝ)) :=
  let p := covariance μ (density e) (density_pos e)
  let z := shell μ e d n y
  let w := wave (cosh a • staggered μ e d) z n
  p.pair w w

theorem compress (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {n : ℕ} {x y : C(I → G,ℝ)} (ux : Uses (inside d 0) x) (uy : Uses (bulk d n) y)
    (a : ℝ)
    (h : let p := covariance μ (density e) (density_pos e)
         p.pair x y = p.pair x x) :
    let p := covariance μ (density e) (density_pos e)
    cosh (n*a)^2 * p.pair x x ≤ waveCost μ e d n a y := by
  let p := covariance μ (density e) (density_pos e)
  have j : Uses {i | 0+n ≤ d i} (shell μ e d n y) := by
    rw [Nat.zero_add]
    exact on_shell μ u b uy
  have f := flat μ u b ux j
  have z : p.Symmetric (staggered μ e d) := Form.symmetric_avg
    (orthogonal μ _ _ (colour d 0)) (orthogonal μ _ _ (colour d 1))
  exact Form.compression z a f ((shell_pair μ e ux y).trans h)

theorem wave_control (e : J → C(I → G,ℝ)) (d : I → ℕ)
    {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (y : C(I → G,ℝ))
    (j : let z := aux (cosh a • staggered μ e d) (shell μ e d n y) n
         let p := covariance μ (density e) (density_pos e)
         2*a^2 * p.pair z z ≤ p.loss (updateLayer μ e d 0) (updateLayer μ e d 1) z) :
    let p := covariance μ (density e) (density_pos e)
    waveCost μ e d n a y ≤ p.pair (shell μ e d n y) (shell μ e d n y) :=
  Form.control (orthogonal μ _ _ (colour d 0)) (orthogonal μ _ _ (colour d 1)) ha _ _ j

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

/-- The variance of the wall projection of `y`, times `cosh (n*a)^2`, is at most the wave cost of `y`.
The projection attains equality in the covariance relation, as `compress` requires. We only need
the original observable in order to integrate it out inside the two layers. -/
theorem compression_walls (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {H W : Set I} (l : LocalRatio (density e) H (H ∪ W)) (w : W ⊆ inside d 0)
    {n : ℕ} {y : C(I → G,ℝ)} (v : Uses (H ∪ W) y) (uy : Uses (bulk d n) y) (a : ℝ) :
    let p := covariance μ (density e) (density_pos e)
    let x := resample μ (density e) (density_pos e) H y
    cosh (n*a)^2 * p.pair x x ≤ waveCost μ e d n a y := by
  let p := covariance μ (density e) (density_pos e)
  let x := resample μ (density e) (density_pos e) H y
  have ux : Uses (inside d 0) x :=
    Uses.mono (wall_projection μ _ _ l v) w
  exact compress μ u b ux uy a ((p.symm x y).trans ((orthogonal μ _ _ H).2 y).symm)

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

/-- The square in the cost gives a factor of sixteen for each
additional physical step when n·a = i·log 4. -/
theorem physical_scale {F A : ℝ} (hf : 0 ≤ F) {n i : ℕ} {a : ℝ}
    (e : (n:ℝ)*a = i * log 4) (h : cosh (n*a)^2 * F ≤ A) :
    F ≤ (4*A) * (1/16:ℝ)^i := by
  have q : (4:ℝ)^i / 2 ≤ cosh (n*a) := by
    rw [e,cosh_eq,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le) (by norm_num)
  have v := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) q 2) hf).trans h
  rw [div_pow,← pow_mul,mul_comm i, pow_mul,show (4:ℝ)^2 = 16 by norm_num] at v
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

end

end
end Theory.WilsonResampling
