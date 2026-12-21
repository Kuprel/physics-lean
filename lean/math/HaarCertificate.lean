import Mathlib

/-!
# Finite translation certificates for strict Haar inequalities

On a compact group with invariant probability, a continuous real
observable has positive integral exactly when a finite nonnegative
combination of left translates is everywhere positive. The coefficients
can be squares of rational numbers and the group elements can come
from any fixed dense sequence. Only the strict sign is asserted.
-/
namespace Theory.HaarCertificate
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

abbrev Code := Σ n : ℕ, Fin n → ℚ × ℕ

theorem countable : Countable Code := inferInstance

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def translate (f : C(G,ℝ)) : C(G,C(G,ℝ)) :=
  (⟨fun p : G × G => f (p.1 * p.2),
    f.continuous.comp (continuous_fst.mul continuous_snd)⟩ : C(G × G,ℝ)).curry

def average (u : ℕ → G) (f : C(G,ℝ)) (a : Code) : C(G,ℝ) :=
  ∑ i, ((a.2 i).1 : ℝ)^2 • translate f (u (a.2 i).2)

def Certifies (u : ℕ → G) (f : C(G,ℝ)) (a : Code) :=
  ∀ x, 0 < average u f a x

theorem formula (u : ℕ → G) (f : C(G,ℝ)) (a : Code) (x : G) :
    average u f a x = ∑ i, ((a.2 i).1 : ℝ)^2 * f (u (a.2 i).2 * x) := by
  rw [average,ContinuousMap.sum_apply]
  rfl

variable [CompactSpace G]

theorem discretize {u : ℕ → G} (d : DenseRange u) (f : C(G,ℝ))
    {O : Set C(G,ℝ)} (o : IsOpen O)
    (p : (O ∩ convexHull ℝ (range (translate f))).Nonempty) :
    ∃ a : Code, average u f a ∈ O := by
  obtain ⟨y,h,l⟩ := p
  obtain ⟨ι,I,w,z,b,_,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp l
  choose v r using hz
  let B (a : ι → ℝ × G) := ∑ i, (a i).1^2 • translate f (a i).2
  have c : Continuous B := by
    unfold B
    fun_prop
  let F : ℚ × ℕ → ℝ × G := Prod.map (fun q => (q:ℝ)) u
  have m : DenseRange F := Rat.denseRange_cast.prodMap d
  have t : (B ⁻¹' O).Nonempty := by
    refine ⟨fun i => (Real.sqrt (w i), v i),?_⟩
    simpa only [mem_preimage,B,Real.sq_sqrt (b _),r] using h
  have j : DenseRange (Pi.map (fun _ : ι => F)) := DenseRange.piMap fun _ => m
  obtain ⟨q,e⟩ := j.exists_mem_open (o.preimage c) t
  let π := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι,q ∘ π⟩,?_⟩
  have eq : average u f ⟨Fintype.card ι,q ∘ π⟩ = B (Pi.map (fun _ : ι => F) q) :=
    π.sum_comp (fun i => ((q i).1 : ℝ)^2 • translate f (u (q i).2))
  rw [eq]
  exact e

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

theorem sufficient [μ.IsMulLeftInvariant] {u : ℕ → G} {f : C(G,ℝ)} {a : Code}
    (h : Certifies u f a) : 0 < ∫ x, f x ∂μ := by
  have i (g : C(G,ℝ)) : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : 0 < ∫ x, average u f a x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (h x).le) (i _)).mpr
    rw [show Function.support (average u f a) = univ from
      eq_univ_of_forall (fun x => (h x).ne'),measure_univ]
    exact one_pos
  simp_rw [formula] at e
  have j (g : G) : Integrable (fun x => f (g*x)) μ := i (translate f g)
  rw [integral_finsetSum Finset.univ (fun k _ => (j (u (a.2 k).2)).const_mul (((a.2 k).1:ℝ)^2))] at e
  simp_rw [integral_const_mul,integral_mul_left_eq_self] at e
  by_contra! z
  exact (not_le.mpr e) (Finset.sum_nonpos fun _ _ =>
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) z)

theorem necessary [μ.IsMulRightInvariant] {u : ℕ → G} (d : DenseRange u)
    {f : C(G,ℝ)} (h : 0 < ∫ x, f x ∂μ) : ∃ a, Certifies u f a := by
  let V := ∫ g, translate f g ∂μ
  have i : Integrable (translate f) μ := (translate f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have k : V ∈ closure (convexHull ℝ (range (translate f))) :=
    (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
      (Eventually.of_forall fun g => subset_closure (subset_convexHull _ _ (mem_range_self g))) i
  have q := mem_closure_iff.mp k _ Metric.isOpen_ball (Metric.mem_ball_self h)
  obtain ⟨a,b⟩ := discretize d f Metric.isOpen_ball q
  refine ⟨a,fun x => ?_⟩
  have e : V x = ∫ g, f g ∂μ := by
    unfold V
    rw [ContinuousMap.integral_apply i]
    exact integral_mul_right_eq_self f x
  rw [Metric.mem_ball,dist_eq_norm] at b
  have t := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm _ x) b
  rw [ContinuousMap.sub_apply,e,Real.norm_eq_abs,abs_lt] at t
  linarith

theorem criterion [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {u : ℕ → G}
    (d : DenseRange u) (f : C(G,ℝ)) :
    (0 < ∫ x, f x ∂μ) ↔ ∃ a, Certifies u f a :=
  ⟨necessary μ d,fun ⟨_,h⟩ => sufficient μ h⟩

end
end Theory.HaarCertificate
