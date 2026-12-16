import FromAxioms.WightmanDomain

/-!
# Vacuum symmetries from covariance and clustering of the moments

The group acts on test functions, hence on lists of test functions.
Only invariance of the numerical correlation functions is needed to
obtain a unitary representation. Clustering along translations singles
out the vacuum line.
-/
namespace FromAxioms.WightmanDomain
noncomputable section
open GramCompletion Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {T G : Type*} [Group G] [MulAction G T]

def transform (g : G) : Module.End ℂ (Words T) :=
  Finsupp.linearCombination ℂ (fun x => ket (x.map (g • ·)))

theorem transform_ket (g : G) (x : List T) :
    transform g (ket x) = ket (x.map (g • ·)) := by
  simp [transform,ket,Finsupp.linearCombination_single]

def action (G T : Type*) [Group G] [MulAction G T] : G →* Module.End ℂ (Words T) where
  toFun := transform
  map_one' := by
    apply LinearMap.ext
    intro x
    induction x using WightmanDomain.induction with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul a x h => simp only [map_smul,h]
    | word x => simp [transform_ket]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    induction x using WightmanDomain.induction with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | smul a x he => simp only [map_smul,he]
    | word x => simp [Module.End.mul_apply,transform_ket,List.map_map,Function.comp_def,mul_smul]

variable {w : Moments T} (M : Model w.core)

theorem invariant (g : G) (cov : ∀ l : List T, w.W (l.map (g • ·)) = w.W l)
    (x y : Words T) : ⟪M.j (transform g x), M.j (transform g y)⟫_ℂ = ⟪M.j x,M.j y⟫_ℂ := by
  induction x using WightmanDomain.induction with
  | zero => simp
  | add u v hu hv => simp only [map_add,inner_add_left,hu,hv]
  | smul a u h => simp only [map_smul,inner_smul_left,h]
  | word u =>
    induction y using WightmanDomain.induction with
    | zero => simp
    | add x y hx hy => simp only [map_add,inner_add_right,hx,hy]
    | smul a v h => simp only [map_smul,inner_smul_right,h]
    | word v =>
      rw [transform_ket, transform_ket, correlation, correlation, ← List.map_reverse,
        ← List.map_append, cov]

structure Motion (G : Type*) [Group G] [MulAction G T] where
  U : G →* (M.F ≃ₗᵢ[ℂ] M.F)
  acts : ∀ g x, U g (M.j x) = M.j (transform g x)

theorem unitary (cov : ∀ (g : G) (l : List T), w.W (l.map (g • ·)) = w.W l) :
    Nonempty (Motion M G) := by
  obtain ⟨U,h⟩ := GramCompletion.extend M (action G T) (fun g v => by
    rw [← M.gram, ← M.gram]
    exact invariant M g (cov g) v v)
  exact ⟨⟨U,h⟩⟩

namespace Motion
variable {M} (D : Motion M G)

theorem vacuum (g : G) : D.U g (Ω M).val = (Ω M).val := by
  change D.U g (M.j (ket [])) = _
  rw [D.acts,transform_ket]
  rfl

theorem covariance (g : G) (f : T) (v : Words T) :
    D.U g (field M f (vector M v)).val =
      (field M (g • f) (vector M (transform g v))).val := by
  rw [field_vector,field_vector]
  change D.U g (M.j _) = M.j _
  rw [D.acts]
  congr 1
  induction v using WightmanDomain.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul a x h => simp only [map_smul,h]
  | word x => rw [prepend_ket,transform_ket,transform_ket,prepend_ket,List.map_cons]

theorem coefficient (g : G) (l r : List T) :
    ⟪M.j (ket l),D.U g (M.j (ket r))⟫_ℂ = w.W (l.reverse ++ r.map (g • ·)) := by
  rw [D.acts,transform_ket,correlation]


variable {a : ℕ → G}

/-- Clustering tested first on individual finite products. -/
def Cluster (w : Moments T) (a : ℕ → G) : Prop :=
  ∀ l r, Tendsto (fun n => w.W (l ++ r.map (a n • ·))) atTop (𝓝 (w.W l * w.W r))

theorem cluster (h : Cluster w a) (x : Words T) (r : List T) :
    Tendsto (fun n => ⟪M.j x, D.U (a n) (M.j (ket r))⟫_ℂ)
      atTop (𝓝 (⟪M.j x,(Ω M).val⟫_ℂ * w.W r)) := by
  induction x using WightmanDomain.induction with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add,inner_add_left,add_mul]
    exact hu.add hv
  | smul b x hx =>
    simp only [map_smul, inner_smul_left, mul_assoc]
    exact hx.const_mul _
  | word x =>
    have e : ⟪M.j (ket x),(Ω M).val⟫_ℂ = w.W x.reverse := by
      change ⟪M.j (ket x),M.j (ket [])⟫_ℂ = _
      rw [correlation,List.append_nil]
    simp only [D.coefficient,e]
    exact h _ _

/-- A fixed vector need not be a polynomial. The estimate is uniform
in the translating element, so density suffices. -/
theorem vacuum_line (h : Cluster w a) (v : M.F) (fixed : ∀ n, D.U (a n) v = v) :
    v = ⟪(Ω M).val,v⟫_ℂ • (Ω M).val := by
  apply word_ext M
  intro r
  let y := M.j (ket r)
  have estimate (x : M.F) :
      ‖⟪v,y⟫_ℂ - ⟪x,(Ω M).val⟫_ℂ * w.W r‖ ≤ ‖v-x‖ * ‖y‖ := by
    refine M.dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro z
    apply le_of_tendsto ((tendsto_const_nhds (x := ⟪v,y⟫_ℂ)).sub (D.cluster h z r)).norm
    filter_upwards with n
    have he : ⟪v,D.U (a n) y⟫_ℂ = ⟪v,y⟫_ℂ := by
      simpa only [fixed n] using (D.U (a n)).inner_map_map (𝕜 := ℂ) v y
    have hb := norm_inner_le_norm (𝕜 := ℂ) (v-M.j z) (D.U (a n) y)
    rw [inner_sub_left,he,LinearIsometryEquiv.norm_map] at hb
    exact hb
  have e := estimate v
  rw [sub_self,norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] at e
  have hv : ⟪(Ω M).val,y⟫_ℂ = w.W r := correlation M [] r
  change ⟪y,v⟫_ℂ = ⟪y,_⟫_ℂ
  rw [← inner_conj_symm, e, map_mul, inner_conj_symm, ← hv, inner_conj_symm,inner_smul_right]


variable [TopologicalSpace G]

/-- Only continuity of the scalar word coefficients is required. -/
theorem strong_continuity
    (cont : ∀ (l r : List T), Continuous (fun g : G => w.W (l ++ r.map (g • ·)))) (x : M.F) :
    Continuous (fun g => D.U g x) := by
  have first (r : List T) : Continuous (fun g => D.U g (M.j (ket r))) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    let y := M.j (ket r)
    have he (g : G) : dist (D.U g y) (D.U b y) =
        Real.sqrt (‖y‖^2 - 2 * (w.W ((r.map (b • ·)).reverse ++ r.map (g • ·))).re + ‖y‖^2) := by
      rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
        LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      unfold y
      rw [D.acts b,transform_ket,D.coefficient]
      rfl
    change Tendsto (fun g => dist (D.U g y) (D.U b y)) _ _
    have hc : Continuous (fun g => dist (D.U g y) (D.U b y)) := by
      simp_rw [he]
      have := cont (r.map (b • ·)).reverse r
      fun_prop
    simpa using hc.tendsto b
  have second (v : Words T) : Continuous (fun g => D.U g (M.j v)) := by
    induction v using WightmanDomain.induction with
    | zero => simp only [map_zero]; exact continuous_const
    | add u v hu hv => simp only [map_add]; exact hu.add hv
    | smul a v h => simp only [map_smul]; exact (continuous_const (y := a)).smul h
    | word r => exact first r
  apply continuous_iff_continuousAt.mpr
  intro b
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨v,hv⟩ := Metric.denseRange_iff.mp M.dense x (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp ((second v).tendsto b) (ε/3) (by positivity)] with g hg
  have h := dist_triangle4 (D.U g x) (D.U g (M.j v)) (D.U b (M.j v)) (D.U b x)
  rw [(D.U g).isometry.dist_eq, (D.U b).isometry.dist_eq,dist_comm (M.j v) x] at h
  exact h.trans_lt (by linarith)


open MeasureTheory

/-- Transfer a spectral support test from finite vacuum sequences to all
vectors. Apply this to every test with Fourier support outside the allowed
momentum cone. The hypothesis uses only the numerical moment form. -/
theorem spectral_test {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (μ : Measure X) (f : X → ℂ) (hf : Integrable f μ)
    (a : X → G) (ha : Continuous a)
    (cont : ∀ (l r : List T), Continuous (fun g : G => w.W (l ++ r.map (g • ·))))
    (vanish : ∀ v u, (∫ t, f t * form w.W v (transform (a t) u) ∂μ) = 0)
    (x y : M.F) : (∫ t, f t * ⟪x,D.U (a t) y⟫_ℂ ∂μ) = 0 := by
  let F := fun (p : M.F × M.F) t => f t * ⟪p.1,D.U (a t) p.2⟫_ℂ
  have hc : Continuous (fun p => ∫ t, F p t ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    refine continuousAt_of_dominated (F := F) ?_ ?_
      (hf.norm.mul_const (‖p.1‖ * ‖p.2‖ + 1)) ?_
    · filter_upwards with z
      exact hf.aestronglyMeasurable.mul
        (continuous_const.inner ((D.strong_continuity cont z.2).comp ha)).aestronglyMeasurable
    · have h : ∀ᶠ z : M.F × M.F in 𝓝 p, ‖z.1‖ * ‖z.2‖ < ‖p.1‖ * ‖p.2‖ + 1 :=
        (continuous_fst.norm.mul continuous_snd.norm).continuousAt.eventually_lt
          continuousAt_const (lt_add_one _)
      filter_upwards [h] with z hz
      filter_upwards with t
      unfold F
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      rw [LinearIsometryEquiv.norm_map]
      exact hz.le
    · filter_upwards with t
      exact continuousAt_const.mul (continuous_fst.continuousAt.inner
        (((D.U (a t)).continuous.comp continuous_snd).continuousAt))
  have e (p : M.F × M.F) : (∫ t, F p t ∂μ) = 0 := by
    refine (M.dense.prodMap M.dense).induction_on p (isClosed_eq hc continuous_const) ?_
    rintro ⟨v,u⟩
    change (∫ t, f t * ⟪M.j v,D.U (a t) (M.j u)⟫_ℂ ∂μ) = 0
    simp only [D.acts,gram]
    exact vanish v u
  exact e (x,y)

end Motion
end
end FromAxioms.WightmanDomain
