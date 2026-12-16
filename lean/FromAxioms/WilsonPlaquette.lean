import FromAxioms.TransportSquare

/-!
# The Euclidean Wilson action

K indexes the base points of the plaquettes, including the case of a single
point. For a spatial field A use Γ u Y x = A (x+u) Y and take two derivatives
in the uniform norm over the compact region K. All estimates then hold
simultaneously at the lattice sites. Work with the real inner product, i.e.
the real part in a unitary representation.
-/

namespace FromAxioms.Wilson
noncomputable section
open NormalCoordinates Filter Topology Metric
open scoped ContDiff InnerProductSpace

variable {V W K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace K] [CompactSpace K]

abbrev Bundle (K W : Type*) [TopologicalSpace K] [NormedAddCommGroup W] [InnerProductSpace ℝ W] :=
  C(K, Endomorphism W)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem preserves {a T : Plane → Bundle K W} (h : Solves a T)
    (ha : ∀ z x v, ⟪v,a z x v⟫_ℝ = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x v, ‖T (r,r) x v‖ = ‖v‖ := by
  have hd : Tendsto (fun r : ℝ => (r,r)) (𝓝 0) (𝓝 (0:Plane)) :=
    continuousAt_id.prodMk_nhds continuousAt_id
  filter_upwards [hd.eventually (vertical h)] with r hr
  intro x v
  let f (t : ℝ) := ‖T (r,t) x v‖^2
  let S := closedBall (0:ℝ) ‖(r,r)‖
  have hz : r ∈ S := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_self]
  have d (t : ℝ) (ht : t ∈ S) : HasDerivAt f 0 t := by
    have hv : HasDerivAt (fun q => T (r,q) x) (-(a (r,t) x * T (r,t) x)) t := by
      let ev : Bundle K W →L[ℝ] Endomorphism W := ContinuousMap.evalCLM ℝ x
      exact ev.hasFDerivAt.comp_hasDerivAt (f := fun q => T (r,q)) (f' := -(a (r,t)*T (r,t))) t
        (hr t ht).2
    have hs := (NormalCoordinates.apply_const hv v).norm_sq
    change HasDerivAt f (2 * ⟪T (r,t) x v, -(a (r,t) x (T (r,t) x v))⟫_ℝ) t at hs
    rwa [inner_neg_right,ha,neg_zero,mul_zero] at hs
  have he := (convex_closedBall (0:ℝ) ‖(r,r)‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (C := 0) (fun t ht => (d t ht).hasDerivWithinAt)
    (fun _ _ => (norm_zero).le) (mem_closedBall_self (norm_nonneg _)) hz
  have hi : T (r,0) = 1 := (hr r hz).1
  have eq : ‖T (r,r) x v‖^2 = ‖v‖^2 := by simpa [f,hi,sub_eq_zero] using he
  nlinarith [norm_nonneg (T (r,r) x v),norm_nonneg v]

variable {Γ : V → V →L[ℝ] Bundle K W} {X Y : V}

def Skew (Γ : V → V →L[ℝ] Bundle K W) :=
  ∀ p u x v, ⟪v,Γ p u x v⟫_ℝ = 0

theorem loop_isometry (s : Square (A := Bundle K W) Γ X Y) (h : Skew Γ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x v, ‖Square.loop (A := Bundle K W) s r x v‖ = ‖v‖ := by
  filter_upwards [preserves s.ha (fun _ => h _ _),preserves s.hb (fun _ => h _ _),
    preserves s.hc (fun _ => h _ _),preserves s.hd (fun _ => h _ _)] with r a b c d
  intro x v
  change ‖s.d (r,r) x (s.c (r,r) x (s.b (r,r) x (s.a (r,r) x v)))‖ = _
  rw [d,c,b,a]


end
end FromAxioms.Wilson

/-! ## Convergence of the action density in the uniform norm -/
namespace FromAxioms.Wilson
noncomputable section
open NormalCoordinates Filter Topology Metric
open scoped ContDiff InnerProductSpace

variable {V W K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace K] [CompactSpace K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem scaled_loop {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {Γ : V → V →L[ℝ] A}
    {X Y : V} (s : Square Γ X Y) (h : ContDiffAt ℝ 2 Γ 0) :
    Tendsto (fun r : ℝ => (r^2)⁻¹ • (1 - s.loop r)) (𝓝[≠] 0) (𝓝 (strength Γ X Y)) := by
  obtain ⟨C,_,hc⟩ := (holonomy s h).exists_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun r => C * ‖r‖) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,hc.bound.filter_mono nhdsWithin_le_nhds] with r hr he
    have hne : r ≠ 0 := hr
    have eq : (r^2)⁻¹ • (1 - s.loop r) - strength Γ X Y =
        (r^2)⁻¹ • -(s.loop r - (1 - r^2 • strength Γ X Y)) := by
      rw [show -(s.loop r - (1 - r^2 • strength Γ X Y)) =
        1 - s.loop r - r^2 • strength Γ X Y by abel,smul_sub _ (1 - s.loop r),inv_smul_smul₀ (by positivity)]
    rw [eq,norm_smul,norm_neg,norm_inv,norm_pow,inv_mul_le_iff₀ (by positivity)]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖r‖^3)] at he
    exact he.trans_eq (by ring)
  · simpa using ((show Continuous (fun r : ℝ => C * ‖r‖) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))

variable {ι : Type*} [Fintype ι] (e : ι → W)

/-- For an orthonormal frame these are N minus the real trace
and half the Hilbert–Schmidt norm squared. Divide by N for normalized trace. -/
def defect (P : Bundle K W) : C(K,ℝ) :=
  ⟨fun x => ∑ i, (1 - ⟪P x (e i),e i⟫_ℝ), by fun_prop⟩

def kinetic (F : Bundle K W) : C(K,ℝ) :=
  ⟨fun x => ∑ i, ‖F x (e i)‖^2 / 2, by fun_prop⟩

theorem continuous_kinetic : Continuous (kinetic (K := K) e) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [kinetic,ContinuousMap.coe_mk]
  fun_prop

omit [CompactSpace K] in
theorem trace_identity (he : ∀ i, ‖e i‖ = 1) (P : Bundle K W)
    (h : ∀ x v, ‖P x v‖ = ‖v‖) (r : ℝ) :
    (r^4)⁻¹ • defect e P = kinetic e ((r^2)⁻¹ • (1-P)) := by
  ext x
  change (r^4)⁻¹ * (∑ i, (1 - ⟪P x (e i),e i⟫_ℝ)) =
    ∑ i, ‖(r^2)⁻¹ • (e i - P x (e i))‖^2 / 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (sq_nonneg r),mul_pow,norm_sub_rev,
    norm_sub_sq_real,h,he]
  ring


abbrev Smooth {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (Γ : V → V →L[ℝ] A) :=
  ContDiffAt ℝ 2 Γ 0

variable {Γ : V → V →L[ℝ] Bundle K W} {X Y : V}

/-- The oriented plane contribution to the Yang–Mills action. -/
theorem density (he : ∀ i, ‖e i‖ = 1) (s : Square (A := Bundle K W) Γ X Y)
    (h : Smooth (A := Bundle K W) Γ) (hs : Skew Γ) :
    Tendsto (fun r : ℝ => (r^4)⁻¹ • defect e (s.loop r)) (𝓝[≠] 0)
      (𝓝 (kinetic e (strength (A := Bundle K W) Γ X Y))) := by
  have ht := (continuous_kinetic (K := K) e).continuousAt.tendsto.comp (scaled_loop s h)
  apply ht.congr'
  filter_upwards [(loop_isometry s hs).filter_mono nhdsWithin_le_nhds] with r hr
  exact (trace_identity e he _ hr r).symm

variable {J : Type*} (sites : ℕ → Finset J) (x : ℕ → J → K) (a : ℕ → ℝ)

def quadrature (n : ℕ) (f : C(K,ℝ)) := ∑ j ∈ sites n, a n ^ 4 * f (x n j)

theorem varying_sum (I : C(K,ℝ) → ℝ)
    (mesh : ∀ f, Tendsto (fun n => quadrature sites x a n f) atTop (𝓝 (I f)))
    {f : ℕ → C(K,ℝ)} {g : C(K,ℝ)} (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => quadrature sites x a n (f n)) atTop (𝓝 (I g)) := by
  have h₀ := ((mesh 1).mul (tendsto_iff_norm_sub_tendsto_zero.mp h))
  rw [mul_zero] at h₀
  have he : Tendsto (fun n => quadrature sites x a n (f n) - quadrature sites x a n g)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀
    filter_upwards with n
    simp only [quadrature,← Finset.sum_sub_distrib,Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ a n ^ 4),
      ContinuousMap.one_apply,mul_one]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (f n - g) (x n j))
      (by positivity)
  simpa using he.add (mesh g)


/-- Sum over the lattice sites and the chosen planes (μ,ν), μ < ν.
The mesh hypothesis is ordinary Riemann convergence for fixed continuous
functions on the region. Each plaquette enters with weight one in four
dimensions. The common coupling and trace normalization may be applied
to both sides. -/
theorem continuum {D : Type*} [Fintype D] {X Y : D → V}
    (s : ∀ i, Square (A := Bundle K W) Γ (X i) (Y i))
    (he : ∀ i, ‖e i‖ = 1) (h : Smooth (A := Bundle K W) Γ) (hs : Skew Γ)
    (ha : Tendsto a atTop (𝓝[≠] 0)) (I : C(K,ℝ) → ℝ)
    (mesh : ∀ f, Tendsto (fun n => quadrature sites x a n f) atTop (𝓝 (I f))) :
    Tendsto (fun n => ∑ i, ∑ j ∈ sites n, defect e ((s i).loop (a n)) (x n j))
      atTop (𝓝 (∑ i, I (kinetic e (strength (A := Bundle K W) Γ (X i) (Y i))))) := by
  apply tendsto_finsetSum
  intro i _
  have ht := varying_sum sites x a I mesh ((density e he (s i) h hs).comp ha)
  apply ht.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin] with n hn
  have hne : a n ≠ 0 := hn
  simp only [quadrature,Function.comp_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 4 hne),one_mul]


end
end FromAxioms.Wilson
