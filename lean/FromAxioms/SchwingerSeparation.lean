import FromAxioms.SchwingerDefect

/-!
# Removing all time coincidences

Approximate a smooth compact test in L¹ by tests with compact support
away from every equal-time plane. The uniform connected bound permits
this approximation even though the derivatives of the cutoffs grow.
-/
namespace FromAxioms.SchwingerSeparation
open Filter Topology Finset MeasureTheory
open BulkDistribution (Plane Test probe Φ)
open BulkState (state)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint tensor)
open SchwingerBlocks (δ dpos small)
open scoped ContDiff
noncomputable section

def distinct (x : Points 4) := Function.Injective (fun i => (x i).1)

theorem generic : ∀ᵐ x : Points 4, distinct x := by
  have h (i j : Fin 4) : ∀ᵐ x : Points 4, (x i).1 = (x j).1 → i = j := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    let L : Points 4 →ₗ[ℝ] ℝ :=
      (LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.proj i : Points 4 →ₗ[ℝ] Plane) - LinearMap.proj j)
    have q : LinearMap.ker L ≠ ⊤ := by
      intro u
      let x : Points 4 := fun k => if k = i then (1,0) else 0
      have b : x ∈ LinearMap.ker L := u.symm ▸ Submodule.mem_top
      change (x i).1 - (x j).1 = 0 at b
      simp [x,Ne.symm e] at b
    apply ae_iff.mpr
    refine measure_mono_null (t := (LinearMap.ker L : Set (Points 4))) ?_
      (Measure.addHaar_submodule volume _ q)
    intro x hx
    exact sub_eq_zero.mpr (Classical.not_imp.mp hx).1
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  exact fun i j => hx i j

def edges := (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2)

def vandermonde (x : Points 4) :=
  ∏ p ∈ edges, ((x p.1).1 - (x p.2).1)^2

theorem smooth : ContDiff ℝ ∞ vandermonde := by
  exact contDiff_prod (f := fun p : Fin 4 × Fin 4 => fun x : Points 4 =>
    ((x p.1).1 - (x p.2).1)^2) fun _ _ => by fun_prop

theorem nonzero {x : Points 4} (a : distinct x) : 0 < vandermonde x := by
  apply prod_pos
  intro p hp
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => (mem_filter.mp hp).2 (a h)))

theorem separate {x : Points 4} (a : 0 < vandermonde x) : distinct x := by
  intro i j h
  change (x i).1 = (x j).1 at h
  by_contra e
  apply a.ne'
  exact prod_eq_zero (mem_filter.mpr ⟨mem_univ (i,j),e⟩ : (i,j) ∈ edges)
    (by change ((x i).1 - (x j).1)^2 = 0; rw [h,sub_self]; norm_num)

def gate (m : ℕ) (x : Points 4) := Real.smoothTransition (vandermonde x / δ m - 1)

theorem regular (m) : ContDiff ℝ ∞ (gate m) :=
  Real.smoothTransition.contDiff.comp ((smooth.div_const _).sub contDiff_const)

theorem retained {x : Points 4} (a : distinct x) : ∀ᶠ m in atTop, gate m x = 1 := by
  filter_upwards [small.eventually (gt_mem_nhds (half_pos (nonzero a)))] with m h
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ (dpos m)]
  linarith only [show δ m < vandermonde x / 2 from h]

def away (F : Joint 4) (a : HasCompactSupport ⇑F) (m : ℕ) : Joint 4 :=
  (a.mul_right (f' := gate m)).toSchwartzMap ((F.smooth ⊤).mul (regular m))

theorem support (F : Joint 4) (a : HasCompactSupport ⇑F) (m : ℕ) :
    ∀ x ∈ tsupport (away F a m), distinct x := by
  have b : tsupport (away F a m) ⊆ {x | δ m ≤ vandermonde x} := by
    apply closure_minimal _ (isClosed_le continuous_const smooth.continuous)
    intro x hx
    change δ m ≤ vandermonde x
    apply le_of_not_gt
    intro e
    have u : gate m x = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (dpos m)).mpr e.le))
    exact hx (show F x * gate m x = 0 by rw [u,mul_zero])
  exact fun x hx => separate ((dpos m).trans_le (b hx))

theorem approximation (F : Joint 4) (a : HasCompactSupport ⇑F) :
    Tendsto (fun m => ∫ x, |F x - away F a m x|) atTop (𝓝 0) := by
  rw [← integral_zero (α := Points 4) (G := ℝ) (μ := volume)]
  refine tendsto_integral_of_dominated_convergence (fun x => |F x|)
    (fun m => (F.continuous.sub (away F a m).continuous).abs.aestronglyMeasurable)
    (F.continuous.integrable_of_hasCompactSupport a).abs (fun m => Eventually.of_forall fun x => ?_) ?_
  · change ‖|F x - F x * gate m x|‖ ≤ |F x|
    have h : 0 ≤ gate m x := Real.smoothTransition.nonneg _
    have q : gate m x ≤ 1 := Real.smoothTransition.le_one _
    rw [Real.norm_eq_abs,abs_abs,← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr q)]
    exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ h)
  filter_upwards [generic] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [retained hx] with m hm
  change (0:ℝ) = |F x - F x * gate m x|
  rw [hm,mul_one,sub_self,abs_zero]

open SchwingerDefect (action connected pairing two)
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

theorem compact_probe : HasCompactSupport (tensor (k := 4) (fun _ => ⇑probe)) := by
  have p : HasCompactSupport ⇑probe :=
    SmoothProbe.supported.comp_homeomorph (Homeomorph.subRight ((1/2,1/2) : Plane))
  apply HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin 4 =>
    (show IsCompact (tsupport ⇑probe) from p))
  intro x hx
  by_contra u
  exact hx (fun i _ => subset_tsupport ⇑probe (show probe (x i) ≠ 0 from
    fun z => u (prod_eq_zero (mem_univ i) z)))

theorem smooth_probe : ContDiff ℝ ∞ (tensor (k := 4) (fun _ => ⇑probe)) := by
  exact contDiff_prod (f := fun i : Fin 4 => fun x : Points 4 => probe (x i))
    fun i _ => (probe.smooth ⊤).comp (by fun_prop)

def product : Joint 4 := compact_probe.toSchwartzMap smooth_probe

include ht hs in
theorem signal : 0 < action t product := by
  have h := SchwingerDefect.on_tensor ht hs (fun _ => probe)
  have e := tendsto_nhds_unique (SchwingerDefect.converges ht hs product) h
  rw [e,neg_pos]
  simp only [connected,pairing,two,prod_const,card_univ,Fintype.card_fin]
  rw [← sq (Φ ht probe)]
  linarith only [BulkDistribution.nonGaussian ht]

include ht hs in
theorem stable (F : Joint 4) (a : HasCompactSupport ⇑F) :
    Tendsto (fun m => action t (away F a m)) atTop (𝓝 (action t F)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (approximation F a).const_mul (SchwingerDefect.price t)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h
  rw [dist_comm,Real.dist_eq]
  exact SchwingerDefect.continuous_bound ht hs F (away F a m) a
    (a.mul_right (f' := gate m))

include ht hs in
/-- A compact smooth witness on the open set of distinct Euclidean times.
The sign of the connected distribution is opposite to that of action. -/
theorem noncontact : ∃ F : Joint 4, HasCompactSupport ⇑F ∧
    (∀ x ∈ tsupport F, Function.Injective (fun i => (x i).1)) ∧ 0 < action t F := by
  have a : HasCompactSupport ⇑product := compact_probe
  obtain ⟨m,h⟩ := ((stable ht hs product a).eventually (lt_mem_nhds (signal ht hs))).exists
  exact ⟨away product a m,a.mul_right (f' := gate m),support product a m,h⟩

end
end FromAxioms.SchwingerSeparation
