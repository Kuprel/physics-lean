import math.SchrodingerDriven
import math.SchrodingerLimits

/-!
# Real potentials as bounded operators on complex L²

Each time slice is measurable in space. Almost every spatial point
sees a continuous function of time. An essential bound on each compact
time interval suffices. In particular no spatial continuity is needed.
-/
namespace Theory.SchrodingerMath.Potential
noncomputable section
open Complex MeasureTheory Filter Topology Set
open scoped InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {v : X → ℝ} {V : ℝ → X → ℝ}

structure Bounded (μ : Measure X) (v : X → ℝ) : Prop where
  measurable : Measurable v
  bound : ∃ C : ℝ, ∀ᵐ x ∂μ, |v x| ≤ C

/-- A bound on each closed time interval permits moving discontinuities
in the spatial profile whenever time continuity holds almost everywhere. -/
structure Admissible (μ : Measure X) (V : ℝ → X → ℝ) : Prop where
  measurable : ∀ t, Measurable (V t)
  continuous : ∀ᵐ x ∂μ, Continuous (fun t => V t x)
  bound : ∀ a b, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, |V t x| ≤ C

theorem Admissible.slice (h : Admissible μ V) (t : ℝ) : Bounded μ (V t) := by
  obtain ⟨C,hc⟩ := h.bound t t
  exact ⟨h.measurable t,C,hc t ⟨le_rfl,le_rfl⟩⟩

theorem Bounded.constant (h : Bounded μ v) : Admissible μ (fun _ => v) :=
  ⟨fun _ => h.measurable,Eventually.of_forall (fun _ => continuous_const),
    fun _ _ => ⟨_,fun _ _ => h.bound.choose_spec⟩⟩

private theorem pointwise (u : Lp ℂ 2 μ) {C : ℝ} (b : ∀ᵐ x ∂μ, |v x| ≤ C) :
    ∀ᵐ x ∂μ, ‖(v x : ℂ) * u x‖ ≤ C * ‖u x‖ := by
  filter_upwards [b] with x hx
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem Bounded.mem (h : Bounded μ v) (u : Lp ℂ 2 μ) :
    MemLp (fun x => (v x : ℂ) * u x) 2 μ :=
  (Lp.memLp u).of_le_mul
    (h.measurable.complex_ofReal.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
    (pointwise u h.bound.choose_spec)

private def linear (h : Bounded μ v) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (h.mem u).toLp _
  map_add' u w := by
    apply Lp.ext
    filter_upwards [(h.mem (u+w)).coeFn_toLp,Lp.coeFn_add u w,
      Lp.coeFn_add ((h.mem u).toLp _) ((h.mem w).toLp _),
      (h.mem u).coeFn_toLp,(h.mem w).coeFn_toLp] with x a b d e f
    simp only [a,d,Pi.add_apply,b,e,f,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(h.mem (c • u)).coeFn_toLp,Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((h.mem u).toLp _),(h.mem u).coeFn_toLp] with x a b d e
    simp only [RingHom.id_apply,a,b,d,e,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def mult (h : Bounded μ v) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (linear h).mkContinuous h.bound.choose (fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ x ∂μ, ‖(h.mem u).toLp _ x‖ ≤ _
    filter_upwards [(h.mem u).coeFn_toLp,pointwise u h.bound.choose_spec] with x hx b
    rwa [hx])

theorem mult_ae (h : Bounded μ v) (u : Lp ℂ 2 μ) :
    ⇑(mult h u) =ᵐ[μ] fun x => (v x : ℂ) * u x := (h.mem u).coeFn_toLp

theorem mult_bound (h : Bounded μ v) {C : ℝ} (hc : 0 ≤ C)
    (b : ∀ᵐ x ∂μ, |v x| ≤ C) : ‖mult h‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mult_ae h u,pointwise u b] with x hx bx
  rwa [hx]

theorem mult_symm (h : Bounded μ v) : (mult h).toLinearMap.IsSymmetric := by
  intro u w
  change ⟪mult h u,w⟫_ℂ = ⟪u,mult h w⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae h u,mult_ae h w] with x a b
  rw [a,b,RCLike.inner_apply,RCLike.inner_apply,map_mul,conj_ofReal]
  ring

def operator (h : Admissible μ V) (t : ℝ) := mult (h.slice t)

/-- Strong continuity follows by dominated convergence on a neighbourhood
of each time. The exceptional sets for the bounds may vary with time. -/
theorem regular (h : Admissible μ V) : Series.Regular (operator h) := by
  intro u
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨C,hc⟩ := h.bound (t-1) (t+1)
  have major (s : ℝ) (hs : s ∈ Icc (t-1) (t+1)) :
      ∀ᵐ x ∂μ, ‖(V s x : ℂ) * u x‖ ≤ ‖C * ‖u x‖‖ := by
    filter_upwards [pointwise u (hc s hs)] with x hx
    exact hx.trans (le_abs_self _)
  refine l2_dominated (f := fun s => operator h s u) ((Lp.memLp u).norm.const_mul C)
    ?_ (fun s => mult_ae (h.slice s) u) ?_ ?_
  · filter_upwards [mult_ae (h.slice t) u,major t ⟨by linarith,by linarith⟩] with x he m
    exact he.symm ▸ m
  · filter_upwards [Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)]
      with s hs
    exact major s hs
  · filter_upwards [h.continuous,mult_ae (h.slice t) u] with x cc e
    change Tendsto _ _ (𝓝 (mult (h.slice t) u x))
    rw [e]
    exact ((continuous_ofReal.comp cc).mul continuous_const).tendsto t

theorem drive (h : Admissible μ V) : Interaction.Drive (operator h) :=
  ⟨regular h,fun t => mult_symm (h.slice t)⟩

end
end Theory.SchrodingerMath.Potential
