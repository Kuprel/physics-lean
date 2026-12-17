import FromAxioms.WilsonChebyshev
import FromAxioms.WilsonReflection

/-!
# Conditional averaging of compact group variables

Start from invariant probability on a finite product and tilt it by a
strictly positive continuous density. Integrating a specified set of
variables gives an orthogonal projection for the covariance form.
For a sum of local interactions, changing all the layers of one parity
moves the support by at most one layer.

This proves the finite propagation hypothesis of the Chebyshev bound
at arbitrary coupling. Exponential decay then follows from a quantitative
estimate on the loss of variance under conditional averaging.
-/

set_option autoImplicit false

namespace FromAxioms.WilsonResampling
open Real Filter Topology Set MeasureTheory WilsonChebyshev
noncomputable section
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A function supported on a set of link indices. -/
def Uses (A : Set I) (f : C(I → G,ℝ)) : Prop :=
  ∀ x y : I → G, EqOn x y A → f x = f y

theorem Uses.mono {A B : Set I} {f : C(I → G,ℝ)} (h : Uses A f) (e : A ⊆ B) :
    Uses B f := fun x y w => h x y (w.mono e)

def mask (A : Set I) (z : I → G) (i : I) := if i ∈ A then z i else 1

theorem mask_mul (A : Set I) (z w : I → G) : mask A (z*w) = mask A z * mask A w := by
  ext i
  by_cases e : i ∈ A <;> simp [mask,e]

theorem mask_sub {A B : Set I} (h : A ⊆ B) (z : I → G) :
    mask B (mask A z) = mask A z := by
  ext i
  by_cases e : i ∈ A
  · simp [mask,e,h e]
  · simp [mask,e]

theorem mask_continuous (A : Set I) : Continuous (mask (G := G) A) := by
  apply continuous_pi
  intro i
  by_cases e : i ∈ A
  · simp only [mask,if_pos e]
    exact continuous_apply i
  · simp only [mask,if_neg e]
    exact continuous_const

theorem mask_agree (A : Set I) (z x : I → G) : EqOn (mask A z * x) x Aᶜ := by
  intro i hi
  simp [mask,show i ∉ A from hi]

theorem Uses.fixed {A : Set I} {f : C(I → G,ℝ)} (e : Uses Aᶜ f) (z x : I → G) :
    f (mask A z * x) = f x := e _ _ (mask_agree A z x)

theorem outside_of_fixed {A : Set I} {f : C(I → G,ℝ)}
    (h : ∀ z x : I → G, f (mask A z * x) = f x) : Uses Aᶜ f := by
  intro x y e
  have k : mask A (x*y⁻¹) * y = x := by
    ext i
    by_cases b : i ∈ A
    · simp [mask,b,mul_assoc]
    · simp [mask,b,e (mem_compl b)]
  exact k ▸ h (x*y⁻¹) y

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

/-- Average a continuous field over an entire set of links, leaving all
remaining coordinates fixed. -/
def prior (A : Set I) : C(I → G,ℝ) →ₗ[ℝ] C(I → G,ℝ) where
  toFun f := ⟨fun x => ∫ z, f (mask A z * x) ∂μ, by
    exact WilsonTransfer.average_cont μ (f := fun x z => f (mask A z * x))
      (f.continuous.comp (((mask_continuous A).comp continuous_snd).mul continuous_fst))⟩
  map_add' f g := by
    ext x
    have c (u : C(I → G,ℝ)) : Integrable (fun z => u (mask A z * x)) μ :=
      (u.continuous.comp ((mask_continuous A).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact integral_add (c f) (c g)
  map_smul' r f := by
    ext x
    exact integral_const_mul r (fun z => f (mask A z * x)) (μ := μ)

theorem prior_apply (A : Set I) (f : C(I → G,ℝ)) (x : I → G) :
    prior μ A f x = ∫ z, f (mask A z * x) ∂μ := rfl

theorem prior_pos (A : Set I) {f : C(I → G,ℝ)} (h : ∀ x, 0 < f x) (x : I → G) :
    0 < prior μ A f x := by
  let v := fun z => f (mask A z * x)
  have c : Continuous v := f.continuous.comp ((mask_continuous A).mul continuous_const)
  have j := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v) (μ := μ)
  apply (integral_pos_iff_support_of_nonneg (fun z => (h _).le) j).mpr
  rw [show Function.support v = univ from eq_univ_of_forall (fun z => (h _).ne'),measure_univ]
  exact one_pos

theorem prior_const (A : Set I) {f : C(I → G,ℝ)} (h : Uses Aᶜ f) : prior μ A f = f := by
  ext x
  simp only [prior_apply,h.fixed,integral_const,probReal_univ,one_smul]

theorem prior_product (A : Set I) {f : C(I → G,ℝ)} (h : Uses Aᶜ f)
    (g : C(I → G,ℝ)) : prior μ A (g*f) = prior μ A g * f := by
  ext x
  simp only [ContinuousMap.mul_apply,prior_apply,h.fixed,integral_mul_const]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

omit [μ.IsMulLeftInvariant] in
theorem prior_outside (A : Set I) (f : C(I → G,ℝ)) : Uses Aᶜ (prior μ A f) := by
  apply outside_of_fixed
  intro z x
  have e (w : I → G) : mask A w * (mask A z * x) = mask A (w*z) * x := by
    rw [mask_mul,mul_assoc]
  simp only [prior_apply,e]
  exact integral_mul_right_eq_self (μ := μ) (fun w => f (mask A w * x)) z

omit [μ.IsMulRightInvariant] in
theorem prior_integral (A : Set I) (f : C(I → G,ℝ)) :
    (∫ x, prior μ A f x ∂μ) = ∫ x, f x ∂μ := by
  let H (x z : I → G) := f (mask A z * x)
  have c : Continuous H.uncurry :=
    f.continuous.comp (((mask_continuous A).comp continuous_snd).mul continuous_fst)
  simp only [prior_apply]
  rw [integral_integral_swap_of_hasCompactSupport (f := H) c (HasCompactSupport.of_compactSpace _)]
  simp only [H,integral_mul_left_eq_self,integral_const,probReal_univ,one_smul]

omit [μ.IsMulRightInvariant] in
theorem prior_nested {A B : Set I} (e : A ⊆ B) (f : C(I → G,ℝ)) :
    prior μ B (prior μ A f) = prior μ B f := by
  ext x
  let H (w z : I → G) := f (mask A z * (mask B w * x))
  have c : Continuous H.uncurry := f.continuous.comp
    (((mask_continuous A).comp continuous_snd).mul
      (((mask_continuous B).comp continuous_fst).mul continuous_const))
  simp only [prior_apply]
  rw [integral_integral_swap_of_hasCompactSupport (f := H) c (HasCompactSupport.of_compactSpace _)]
  have d (z : I → G) : (∫ w, H w z ∂μ) = prior μ B f x := by
    have k (w : I → G) : H w z = f (mask B (mask A z * w) * x) := by
      simp only [H,mask_mul B,mask_sub e,mul_assoc]
    simp only [k]
    exact integral_mul_left_eq_self (μ := μ) (fun w => f (mask B w * x)) (mask A z)
  simp only [d,integral_const,probReal_univ,one_smul]
  rfl

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

/-- Conditional mean for the tilted Haar law. All normalizing integrals
are strictly positive, also when the set is empty or the whole lattice. -/
def resample (A : Set I) : C(I → G,ℝ) →ₗ[ℝ] C(I → G,ℝ) where
  toFun f := ⟨fun x => prior μ A (D*f) x / prior μ A D x, by
    exact (prior μ A (D*f)).continuous.div (prior μ A D).continuous
      (fun x => (prior_pos μ A hd x).ne')⟩
  map_add' f g := by
    ext x
    simp only [ContinuousMap.coe_mk,mul_add,map_add,ContinuousMap.add_apply,add_div]
  map_smul' r f := by
    ext x
    simp only [ContinuousMap.coe_mk,mul_smul_comm,map_smul,ContinuousMap.smul_apply,
      smul_eq_mul,RingHom.id_apply,mul_div_assoc]

theorem resample_apply (A : Set I) (f : C(I → G,ℝ)) (x : I → G) :
    resample μ D hd A f x = prior μ A (D*f) x / prior μ A D x := rfl

theorem resample_fixed (A : Set I) {f : C(I → G,ℝ)} (h : Uses Aᶜ f) :
    resample μ D hd A f = f := by
  ext x
  rw [resample_apply,prior_product _ _ h,ContinuousMap.mul_apply,
    mul_div_cancel_left₀ _ (prior_pos μ A hd x).ne']

variable [μ.IsMulRightInvariant]

theorem resample_outside (A : Set I) (f : C(I → G,ℝ)) :
    Uses Aᶜ (resample μ D hd A f) := by
  intro x y e
  rw [resample_apply,resample_apply,prior_outside μ A (D*f) x y e,prior_outside μ A D x y e]

theorem resample_num (A : Set I) (f : C(I → G,ℝ)) :
    prior μ A (D * resample μ D hd A f) = prior μ A (D*f) := by
  rw [prior_product _ _ (resample_outside μ D hd A f)]
  ext x
  rw [ContinuousMap.mul_apply,resample_apply,mul_div_cancel₀ _ (prior_pos μ A hd x).ne']

variable [μ.IsMulLeftInvariant]

theorem resample_nested {A B : Set I} (e : A ⊆ B) (f : C(I → G,ℝ)) :
    resample μ D hd B (resample μ D hd A f) = resample μ D hd B f := by
  ext x
  rw [resample_apply,resample_apply μ D hd B f,← prior_nested μ e (D * resample μ D hd A f),
    resample_num,prior_nested μ e]

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

theorem int_cont (f : C(I → G,ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hd in
theorem partition_pos : 0 < ∫ x, D x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (hd x).le) (int_cont μ D)).mpr
  rw [show Function.support D = univ from eq_univ_of_forall (fun x => (hd x).ne'),measure_univ]
  exact one_pos

def mean : C(I → G,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∫ x, (D*f) x ∂μ) / (∫ x, D x ∂μ)
  map_add' f g := by
    rw [mul_add]
    simp only [ContinuousMap.add_apply,integral_add (int_cont μ (D*f)) (int_cont μ (D*g)),add_div]
  map_smul' r f := by
    simp only [mul_smul_comm,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,
      RingHom.id_apply,mul_div_assoc]

include hd in
theorem mean_one : mean μ D 1 = 1 := by
  change (∫ x, (D*1) x ∂μ) / (∫ x, D x ∂μ) = 1
  rw [mul_one,div_self (partition_pos μ D hd).ne']

include hd in
theorem mean_square (f : C(I → G,ℝ)) : 0 ≤ mean μ D (f*f) := by
  refine div_nonneg (integral_nonneg fun x => ?_) (partition_pos μ D hd).le
  exact mul_nonneg (hd x).le (mul_self_nonneg _)

include hd in
theorem variance_nonneg (f : C(I → G,ℝ)) :
    0 ≤ mean μ D (f*f) - mean μ D f * mean μ D f := by
  have h := mean_square μ D hd (f - mean μ D f • 1)
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    map_sub,map_smul,smul_eq_mul,mean_one μ D hd] at h
  linarith

def covariance : Form C(I → G,ℝ) where
  pair := LinearMap.mk₂ ℝ (fun f g => mean μ D (f*g) - mean μ D f * mean μ D g)
    (fun f g u => by simp only [add_mul,map_add]; ring)
    (fun r f g => by simp only [smul_mul_assoc,map_smul,smul_eq_mul]; ring)
    (fun f g u => by simp only [mul_add,map_add]; ring)
    (fun r f g => by simp only [mul_smul_comm,map_smul,smul_eq_mul]; ring)
  symm f g := by
    change mean μ D (f*g) - mean μ D f * mean μ D g = mean μ D (g*f) - mean μ D g * mean μ D f
    rw [mul_comm f g,mul_comm (mean μ D f) (mean μ D g)]
  nonneg f := variance_nonneg μ D hd f

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem mean_resample (A : Set I) (f : C(I → G,ℝ)) :
    mean μ D (resample μ D hd A f) = mean μ D f := by
  change (∫ x, (D * resample μ D hd A f) x ∂μ) / (∫ x, D x ∂μ) =
    (∫ x, (D*f) x ∂μ) / (∫ x, D x ∂μ)
  rw [← prior_integral μ A (D * resample μ D hd A f),resample_num,prior_integral]

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem resample_product (A : Set I) (f : C(I → G,ℝ)) {g : C(I → G,ℝ)} (e : Uses Aᶜ g) :
    resample μ D hd A (f*g) = resample μ D hd A f * g := by
  ext x
  rw [ContinuousMap.mul_apply,resample_apply,resample_apply,← mul_assoc,
    prior_product _ _ e,ContinuousMap.mul_apply,div_mul_eq_mul_div]

theorem pair_preserved (A : Set I) (f : C(I → G,ℝ)) {g : C(I → G,ℝ)} (e : Uses Aᶜ g) :
    (covariance μ D hd).pair (resample μ D hd A f) g =
    (covariance μ D hd).pair f g := by
  change mean μ D (resample μ D hd A f*g) - mean μ D (resample μ D hd A f) * mean μ D g =
    mean μ D (f*g) - mean μ D f * mean μ D g
  rw [← resample_product _ _ hd A f e,mean_resample,mean_resample]

theorem orthogonal (A : Set I) : (covariance μ D hd).Orthogonal (resample μ D hd A) := by
  have e (f g) := pair_preserved μ D hd A f (resample_outside μ D hd A g)
  let p := covariance μ D hd
  constructor
  · intro f g
    let R := resample μ D hd A
    calc
      _ = p.pair g (R f) := p.symm _ _
      _ = p.pair (R g) (R f) := (e g f).symm
      _ = p.pair (R f) (R g) := p.symm _ _
      _ = p.pair f (R g) := e f g
  · intro f
    exact e f f

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]

variable (D : C(I → G,ℝ)) (hd : ∀ x, 0 < D x)

/-- The ratio of two weights with matching local environments is
independent of a common update on A. No bound on the energy occurs. -/
def LocalRatio (D : C(I → G,ℝ)) (A B : Set I) : Prop :=
  ∀ x y : I → G, EqOn x y B → ∃ r : ℝ, 0 < r ∧
    ∀ z, D (mask A z*x) = r * D (mask A z*y)

theorem resample_local {A S B : Set I} (e : S ⊆ B) (l : LocalRatio D A B)
    {f : C(I → G,ℝ)} (u : Uses S f) : Uses B (resample μ D hd A f) := by
  intro x y w
  obtain ⟨r,hr,b⟩ := l x y w
  have k (z : I → G) : f (mask A z*x) = f (mask A z*y) :=
    u _ _ fun i hi => by simp only [Pi.mul_apply,w (e hi)]
  rw [resample_apply,resample_apply]
  simp only [prior_apply,ContinuousMap.mul_apply,b,k,mul_assoc,integral_const_mul]
  exact mul_div_mul_left _ _ hr.ne'

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- If A is the active part of a larger update L and B contains its
interaction neighbourhood, the larger update acts just like A on f. -/
theorem restrict_update {A L S B : Set I} (a : A ⊆ L) (o : B ∩ L ⊆ A)
    (e : S ⊆ B) (l : LocalRatio D A B) {f : C(I → G,ℝ)} (u : Uses S f) :
    resample μ D hd L f = resample μ D hd A f := by
  have b := resample_local μ D hd e l u
  have c := resample_outside μ D hd A f
  have h : Uses Lᶜ (resample μ D hd A f) := by
    intro x y z
    let w := fun i => if i ∈ B then x i else y i
    have t : EqOn x w B := fun i hi => (if_pos hi).symm
    have s : EqOn w y Aᶜ := by
      intro i hi
      by_cases j : i ∈ B
      · rw [show w i = x i from if_pos j]
        exact z (show i ∉ L from fun r => hi (o ⟨j,r⟩))
      exact if_neg j
    exact (b x w t).trans (c w y s)
  exact (resample_nested μ D hd a f).symm.trans (resample_fixed μ D hd L h)

end

section
variable {J : Type} [Fintype J]

/-- The exact Gibbs weight as a product of local factors, with no
smallness condition on the action. -/
def density (e : J → C(I → G,ℝ)) : C(I → G,ℝ) :=
  ⟨fun x => exp (-(∑ j, e j x)),by
    apply Real.continuous_exp.comp
    exact (continuous_finsetSum _ (fun j _ => (e j).continuous)).neg⟩

theorem density_pos (e : J → C(I → G,ℝ)) (x : I → G) : 0 < density e x := exp_pos _

theorem density_ratio {e : J → C(I → G,ℝ)} {s : J → Set I} (u : ∀ j, Uses (s j) (e j))
    {A B : Set I} (h : ∀ j, (s j ∩ A).Nonempty → s j ⊆ B) : LocalRatio (density e) A B := by
  intro x y w
  refine ⟨density e x / density e y,div_pos (density_pos _ _) (density_pos _ _),fun z => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (density_pos _ y).ne']
  simp only [density,ContinuousMap.coe_mk,← exp_add,← neg_add,← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (s j ∩ A).Nonempty
  · have b := h j hj
    rw [u j x y (w.mono b),u j (mask A z*x) (mask A z*y)
      (fun i hi => by simp only [Pi.mul_apply,w (b hi)]),add_comm]
  · have b : s j ⊆ Aᶜ := fun i hi ha => hj ⟨i,hi,ha⟩
    rw [u j _ _ ((mask_agree A z x).mono b),u j _ _ ((mask_agree A z y).mono b)]

end

section
/-- Distance sublevel sets and the two sets of alternating layers. -/
def inside (d : I → ℕ) (m : ℕ) := {i | d i ≤ m}
def colour (d : I → ℕ) (s : ℕ) := {i | d i % 2 = s}
def active (d : I → ℕ) (s m : ℕ) := colour d s ∩ inside d m
def enlarged (d : I → ℕ) (s m : ℕ) :=
  {i | d i ≤ m+1 ∧ (d i % 2 = s → d i ≤ m)}

variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

def Slow (d : I → ℕ) (s : J → Set I) :=
  ∀ j, ∀ i ∈ s j, ∀ k ∈ s j, d i ≤ d k + 1

theorem slow_ratio (u : ∀ j, Uses (s j) (e j)) (b : Slow d s) (r m : ℕ) :
    LocalRatio (density e) (active d r m) (enlarged d r m) := by
  refine density_ratio u ?_
  rintro j ⟨i,hi,hr,hm⟩ k hk
  change d i % 2 = r at hr
  change d i ≤ m at hm
  have a := b j k hk i hi
  change d k ≤ m+1 ∧ (d k % 2 = r → d k ≤ m)
  omega

theorem inside_enlarged (d : I → ℕ) (s m : ℕ) :
    inside d m ⊆ enlarged d s m :=
  fun _ e => ⟨Nat.le_succ_of_le e,fun _ => e⟩

theorem enlarged_colour (d : I → ℕ) (s m : ℕ) :
    enlarged d s m ∩ colour d s ⊆ active d s m :=
  fun _ h => ⟨h.2,h.1.2 h.2⟩

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

/-- Simultaneous heat-bath update of every layer of one parity. -/
def updateLayer (e : J → C(I → G,ℝ)) (d : I → ℕ) (r : ℕ) :=
  resample μ (density e) (density_pos e) (colour d r)

def staggered (e : J → C(I → G,ℝ)) (d : I → ℕ) :=
  WilsonChebyshev.average (updateLayer μ e d 0) (updateLayer μ e d 1)

theorem one_layer (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {m : ℕ} {f : C(I → G,ℝ)} (uf : Uses (inside d m) f) (r : ℕ) :
    updateLayer μ e d r f =
      resample μ (density e) (density_pos e) (active d r m) f :=
  restrict_update μ (density e) (density_pos e) inter_subset_left (enlarged_colour d r m)
    (inside_enlarged d r m) (slow_ratio u b r m) uf

theorem one_speed (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {m : ℕ} {f : C(I → G,ℝ)} (uf : Uses (inside d m) f) (r : ℕ) :
    Uses (inside d (m+1)) (updateLayer μ e d r f) := by
  rw [one_layer μ u b uf r]
  exact Uses.mono (resample_local μ (density e) (density_pos e) (inside_enlarged d r m)
    (slow_ratio u b r m) uf) fun _ h => h.1

theorem speed (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {m : ℕ} {f : C(I → G,ℝ)} (uf : Uses (inside d m) f) :
    Uses (inside d (m+1)) (staggered μ e d f) := by
  intro x y h
  simp only [staggered,WilsonChebyshev.average,LinearMap.smul_apply,LinearMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.add_apply,one_speed μ u b uf 0 x y h,
    one_speed μ u b uf 1 x y h]

theorem speed_iterate (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {m : ℕ} {f : C(I → G,ℝ)} (uf : Uses (inside d m) f) (n : ℕ) :
    Uses (inside d (m+n)) ((staggered μ e d)^[n] f) := by
  induction n with
  | zero => exact uf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact speed μ u b ih

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

theorem untouched (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {m : ℕ} {f g : C(I → G,ℝ)} (uf : Uses (inside d m) f) (ug : Uses (inside d m)ᶜ g) :
    Form.pair (covariance μ (density e) (density_pos e)) (staggered μ e d f) g =
    Form.pair (covariance μ (density e) (density_pos e)) f g := by
  have eq (r : ℕ) :
      Form.pair (covariance μ (density e) (density_pos e)) (updateLayer μ e d r f) g =
      Form.pair (covariance μ (density e) (density_pos e)) f g := by
    rw [one_layer μ u b uf]
    exact pair_preserved μ _ _ _ f (Uses.mono ug (compl_subset_compl.mpr inter_subset_right))
  simp only [staggered,WilsonChebyshev.average,LinearMap.smul_apply,LinearMap.add_apply,map_smul,
    map_add,smul_eq_mul,eq]
  ring

theorem flat (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {m n : ℕ} {f g : C(I → G,ℝ)} (uf : Uses (inside d m) f)
    (ug : Uses {i | m+n ≤ d i} g) :
    Form.Flat (covariance μ (density e) (density_pos e)) (staggered μ e d) f g n := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have t : Uses (inside d (m+j))ᶜ g := by
      refine Uses.mono ug ?_
      intro i hi
      change m+n ≤ d i at hi
      change ¬ d i ≤ m+j
      omega
    rw [Function.iterate_succ_apply',untouched μ u b (speed_iterate μ u b uf j) t]
    exact ih (by omega)

end

section
variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

variable {J : Type} [Fintype J] {s : J → Set I} {d : I → ℕ} {e : J → C(I → G,ℝ)}

/-- Link-local decay from an estimate on just one polynomial of
a single heat-bath sweep. -/
theorem test_decay (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {m n : ℕ} {f g : C(I → G,ℝ)} (uf : Uses (inside d m) f)
    (ug : Uses {i | m+n ≤ d i} g)
    {a : ℝ} (ha : 0 ≤ a)
    (j : let p := covariance μ (density e) (density_pos e)
         let z := WilsonChebyshev.aux (cosh a • staggered μ e d) f n
         2*a^2 * Form.pair p z z ≤ Form.loss p (updateLayer μ e d 0) (updateLayer μ e d 1) z) :
    let p := covariance μ (density e) (density_pos e)
    (cosh (n*a)*Form.pair p f g)^2 ≤ Form.pair p f f * Form.pair p g g :=
  Form.tested (orthogonal μ _ _ (colour d 0)) (orthogonal μ _ _ (colour d 1))
    ha (flat μ u b uf ug) j

theorem cluster (u : ∀ j, Uses (s j) (e j)) (b : Slow d s)
    {m n : ℕ} {f g : C(I → G,ℝ)} (uf : Uses (inside d m) f)
    (ug : Uses {i | m+n ≤ d i} g)
    {a : ℝ} (ha : 0 ≤ a)
    (c : Form.Poincare (covariance μ (density e) (density_pos e))
      (updateLayer μ e d 0) (updateLayer μ e d 1) a)
    {A : ℝ} (hA : 0 ≤ A)
    (bd : let p := covariance μ (density e) (density_pos e)
          Form.pair p f f * Form.pair p g g ≤ A^2) :
    |Form.pair (covariance μ (density e) (density_pos e)) f g| ≤ 2*A*exp (-(n*a)) :=
  Form.accelerated (orthogonal μ _ _ (colour d 0)) (orthogonal μ _ _ (colour d 1))
    ha c (flat μ u b uf ug) hA bd

end

end
end FromAxioms.WilsonResampling
