import FromAxioms.Postselection

/-!
# Limits of correlations near a pure marginal

In a finite-dimensional face, approach an extreme point of the closure.
Every subsequence of a conditional split has a convergent subsequence.
The extreme point forces the two positive-weight limits to agree. This
controls each joint reading and hence every linear functional of the table.
No limit is required to be a physical preparation.
-/
namespace FromAxioms.ProductLimits
open StateCount Apart Products TestCones FiniteMixtures Set Filter
open scoped Topology TensorProduct
noncomputable section

variable {A B P : StateCount.System} (T : LocalTomography A B P)
  (D : TestsFor A) (R : TestsFor B)

def part (v : Weight B) (b : B.Space) := base v ∩ (ideal b : Set B.Space)
def hull (v : Weight B) (b : B.Space) := closure (coords B.Space '' part v b)

theorem compact (b : B.Space) : IsCompact (hull R.weight b) := by
  let C := coords B.Space
  choose M hM using fun i => R.bounded (LinearMap.proj i ∘ₗ C.toLinearMap)
  refine (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun i => (abs_le.mp (hM i x hx.1)).1, fun i => (abs_le.mp (hM i x hx.1)).2⟩

theorem self_ideal {x : B.Space} (hx : x ∈ B.cone) : x ∈ ideal x :=
  ⟨1,zero_le_one,by rw [one_smul,sub_self]; exact B.zero,
    by rw [one_smul]; exact B.plus hx hx⟩

theorem dominated {x y b : B.Space} (hx : x ∈ B.cone)
    (hy : y - x ∈ B.cone) (hb : y ∈ ideal b) : x ∈ ideal b := by
  obtain ⟨r,hr,h,_⟩ := hb
  exact ideal_mono (x := r • b) (y := x)
    (by rw [show r • b - x = r • b - y + (y-x) by abel]; exact B.plus h hy) (self_ideal hx)
    |> ideal_scale b hr

theorem split_limit {b : B.Space} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) {s u v : ℕ → B.Space} (hs : ∀ i, s i ∈ part R.weight b)
    (hu : ∀ i, u i ∈ B.cone) (hv : ∀ i, v i ∈ B.cone)
    (hup : ∀ i, R.total (u i) = p) (hvq : ∀ i, R.total (v i) = q)
    (he : ∀ i, u i + v i = s i) {y : B.Space}
    (hy : coords B.Space y ∈ (hull R.weight b).extremePoints ℝ)
    (hlim : Tendsto (fun i => coords B.Space (s i)) atTop (𝓝 (coords B.Space y))) :
    Tendsto (fun i => coords B.Space (u i)) atTop (𝓝 (coords B.Space (p • y))) := by
  let C := coords B.Space
  have zero {x : B.Space} (hx : x ∈ B.cone) (hz : R.total x = 0) : x = 0 :=
    by_contradiction fun hn => (R.weight.pos _ hx hn).ne' hz
  rcases hp.eq_or_lt with hp | hp
  · have h0 (i) := zero (hu i) ((hup i).trans hp.symm)
    simp [h0,← hp]
  rcases hq.eq_or_lt with hq | hq
  · have h0 (i) := zero (hv i) ((hvq i).trans hq.symm)
    have he' (i) : u i = s i := by simpa [h0] using he i
    simpa only [he',show p=1 by linarith,one_smul] using hlim
  have hu' (i) : C (p⁻¹ • u i) ∈ hull R.weight b := by
    refine subset_closure ⟨_,⟨⟨B.scale (hu i) _ (by positivity),?_⟩,
      (ideal b).smul_mem _ (dominated (hu i) ?_ (hs i).2)⟩,rfl⟩
    · change R.total _ = _
      rw [map_smul,hup,smul_eq_mul,inv_mul_cancel₀ hp.ne']
    · rw [← he,add_sub_cancel_left]; exact hv i
  have hv' (i) : C (q⁻¹ • v i) ∈ hull R.weight b := by
    refine subset_closure ⟨_,⟨⟨B.scale (hv i) _ (by positivity),?_⟩,
      (ideal b).smul_mem _ (dominated (hv i) ?_ (hs i).2)⟩,rfl⟩
    · change R.total _ = _
      rw [map_smul,hvq,smul_eq_mul,inv_mul_cancel₀ hq.ne']
    · rw [← he,add_sub_cancel_right]; exact hu i
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨⟨a,d⟩,⟨ha,hd⟩,ms,hms,ht⟩ :=
    ((compact R b).prod (compact R b)).tendsto_subseq
      (x := fun i => (C (p⁻¹ • u (ns i)),C (q⁻¹ • v (ns i))))
      (fun i => ⟨hu' _,hv' _⟩)
  have hut : Tendsto (fun i => C (u (ns (ms i)))) atTop (𝓝 (p • a)) := by
    simpa [Function.comp_def,← map_smul,smul_smul,mul_inv_cancel₀ hp.ne'] using
      ((continuous_fst.tendsto _).comp ht).const_smul p
  have hvt : Tendsto (fun i => C (v (ns (ms i)))) atTop (𝓝 (q • d)) := by
    simpa [Function.comp_def,← map_smul,smul_smul,mul_inv_cancel₀ hq.ne'] using
      ((continuous_snd.tendsto _).comp ht).const_smul q
  have he' : p • a + q • d = C y := by
    apply tendsto_nhds_unique (hut.add hvt)
    simp only [← map_add,he]
    exact hlim.comp (hns.comp hms.tendsto_atTop)
  have ha' : a = C y :=
    (mem_extremePoints_iff_left.mp hy).2 _ ha _ hd ⟨p,q,hp,hq,hpq,he'⟩
  rw [ha'] at hut
  exact ⟨ms,by rw [map_smul]; exact hut⟩


theorem read (t : A.Space ⊗[ℝ] B.Space) (e : Module.Dual ℝ A.Space)
    (g : Module.Dual ℝ B.Space) :
    TensorProduct.dualDistrib ℝ _ _ (e ⊗ₜ g) t = g (slice t e) := by
  induction t with
  | zero => simp [slice]
  | tmul x y => rw [slice_product,TensorProduct.dualDistrib_apply,map_smul,smul_eq_mul]
  | add x y hx hy =>
    rw [map_add,hx,hy]
    simp [slice]

theorem dual_limit {t : ℕ → A.Space ⊗[ℝ] B.Space} {w : A.Space ⊗[ℝ] B.Space}
    (h : ∀ e ∈ D.tests, Tendsto (fun n => coords B.Space (slice (t n) e))
      atTop (𝓝 (coords B.Space (slice w e))))
    (L : Module.Dual ℝ (A.Space ⊗[ℝ] B.Space)) :
    Tendsto (fun n => L (t n)) atTop (𝓝 (L w)) := by
  obtain ⟨v,rfl⟩ := (TensorProduct.dualDistribEquiv ℝ A.Space B.Space).surjective L
  change Tendsto (fun n => TensorProduct.dualDistrib ℝ _ _ v (t n))
    atTop (𝓝 (TensorProduct.dualDistrib ℝ _ _ v w))
  induction v with
  | zero => simp
  | add x y hx hy => simpa only [map_add,LinearMap.add_apply] using hx.add hy
  | tmul e g =>
    simp only [read]
    have he : e ∈ Submodule.span ℝ D.tests := by rw [span_tests _ D.separates]; trivial
    induction he using Submodule.span_induction with
    | mem f hf =>
      let F := g ∘ₗ (coords B.Space).symm.toLinearMap
      simpa [F,Function.comp_def] using
        (F.continuous_of_finiteDimensional.tendsto _).comp (h f hf)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul r _ _ hx => simpa only [map_smul] using hx.const_smul r

variable {T D R}

/-- The marginal can be approached from inside its own face. -/
theorem nonneg_on_product {a : A.Space} {b : B.Space} (ha : a ∈ base D.weight)
    (hy : b ∈ base R.weight)
    (hc : Conditions T D.weight D.tests)
    (L : Module.Dual ℝ (A.Space ⊗[ℝ] B.Space))
    (ht : ∀ y ∈ part R.weight b, ∃ z, Marginals T D.weight R.weight D.tests a y z ∧
      0 ≤ L (T.table z)) : 0 ≤ L (a ⊗ₜ[ℝ] b) := by
  let C := coords B.Space
  let F := L ∘ₗ TensorProduct.mk ℝ A.Space B.Space a ∘ₗ C.symm.toLinearMap
  let H := hull R.weight b
  have hconv : Convex ℝ H :=
    (((base_convex R.weight).inter (ideal b).convex).linear_image C.toLinearMap).closure
  have hpos : H.extremePoints ℝ ⊆ {y | 0 ≤ F y} := by
    intro u hu
    obtain ⟨y,rfl⟩ := C.surjective u
    obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp hu.1
    choose s hs he using hv
    choose z hz hz' using fun i => ht _ (hs i)
    have hlim : Tendsto (fun i => C (s i)) atTop (𝓝 (C y)) := by
      rwa [show (fun i => C (s i)) = v from funext he]
    have hread (e) (he : e ∈ D.tests) :
        Tendsto (fun i => C (slice (T.table (z i)) e)) atTop
          (𝓝 (C (slice (a ⊗ₜ[ℝ] y) e))) := by
      let f := D.total - e
      have hf := D.complement _ he
      rw [slice_product]
      exact split_limit R (D.valid _ he _ ha.1) (D.valid _ hf _ ha.1)
        (by rw [LinearMap.sub_apply,add_sub_cancel]; exact ha.2) hs
        (fun i => (hc _ (hz i).1 e he).1) (fun i => (hc _ (hz i).1 e he).2)
        (fun i => (hz i).2.1 _ he) (fun i => (hz i).2.1 _ hf)
        (fun i => by rw [← map_add,add_sub_cancel]; exact (hz i).2.2) hu hlim
    change 0 ≤ L (a ⊗ₜ[ℝ] C.symm (C y))
    rw [C.symm_apply_apply]
    exact ge_of_tendsto' (dual_limit D (t := fun i => T.table (z i)) hread L) hz'
  have hh := closure_minimal (convexHull_min hpos
    ((convex_Ici (0 : ℝ)).linear_preimage F))
    (isClosed_le continuous_const F.continuous_of_finiteDimensional)
  rw [closure_convexHull_extremePoints (compact R b) hconv] at hh
  have hb : C b ∈ H := subset_closure ⟨b,⟨hy,self_ideal hy.1⟩,rfl⟩
  have h : 0 ≤ L (a ⊗ₜ[ℝ] C.symm (C b)) := hh hb
  rwa [C.symm_apply_apply] at h

end
end FromAxioms.ProductLimits
