import FromAxioms.QuarticLattice
import FromAxioms.SchwingerLimit
import FromAxioms.SchwingerMass

/-!
# What remains uniform in a joint lattice and volume limit

A sufficient criterion for the massive, non-Gaussian part of the
construction. The estimates below concern regulated correlations only.
The same limiting functional witnesses the strict fourth cumulant,
the spectral gap and real-time boundary values.

The uniform insertion bound, the test-space bounds and positivity in
Family, the identification of regulated tests, and exponential clustering
are hypotheses. Their verification for the square lattice and the proof
of the full spacetime field axioms are separate problems.
-/
namespace FromAxioms.QuarticLimit
open QuarticLattice QuarticResponse SchwingerData SchwingerTime SchwingerLimit
open SchwingerMass SchwingerSpectrum GramCompletion Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]
  {D : Data V B P Q} (A : Family (atTop : Filter ℕ) D) (L : Regular D)

def ordered (f g : D.words) : D.laplace := ⟨_,D.ordered f g⟩

/-- A bound for each ordered word, uniform in the cutoff for each fixed
time separation. The cutoff threshold can depend on the separation. -/
def Clustering (Δ : ℝ) : Prop :=
  ∀ f : D.words, ∃ C : ℝ, ∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ᶠ n in atTop,
    (A.S n (ordered f ⟨_,L.translate t ht f⟩)).re -
      ‖A.S n (ordered D.empty f)‖^2 ≤ C * Real.exp (-Δ*t)

/-- One fixed smearing, with the same second and fourth tests for all
cutoffs. Discretization errors tending to zero are allowed. -/
def Matches (m t : ℝ) (f : ∀ n, Site n → ℝ) (k : ℕ) (u : D.laplace) : Prop :=
  Tendsto (fun n => (A.S n u).re - (grid n m).moment (probe n m (f n)) k t) atTop (𝓝 0)

/-- Weighted, locally summable tree bounds on the two inserted Wick vertices. -/
def Insertions (m t C R : ℝ) (f : ∀ n, Site n → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t, Cluster (grid n m) (probe n m (f n)) s C R

variable {Δ m t C R : ℝ} [IsUniformAddGroup B] [ContinuousConstSMul ℂ B]

theorem convergence (u : D.laplace) :
    Tendsto (fun n => A.S n u) (along atTop) (𝓝 (A.result.W u.val)) := by
  rw [A.result.restrict u]
  exact A.tends u

theorem decay (h : Clustering A L Δ) :
    Decay (A.regular L) Δ := by
  intro f
  obtain ⟨c,hc⟩ := h f
  refine ⟨c,fun s hs => ?_⟩
  have v := (Complex.continuous_re.tendsto _).comp
    (convergence A (ordered f ⟨_,L.translate s hs f⟩))
  have w := (convergence A (ordered D.empty f)).norm.pow 2
  exact le_of_tendsto (v.sub w) ((hc s hs).filter_mono (refines atTop))

theorem moments {f : ∀ n, Site n → ℝ} {k : ℕ} {u : D.laplace}
    (h : Matches A m t f k u) :
    Tendsto (fun n => (grid n m).moment (probe n m (f n)) k t) (along atTop)
      (𝓝 (A.result.W u.val).re) := by
  have v := (Complex.continuous_re.tendsto _).comp (convergence A u)
  have p := v.sub (h.mono_left (refines atTop))
  simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using! p

theorem strict (hm : 0 < m) (ht : 0 < t) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (small : 3*C*R^2*t ≤ 12) {f : ∀ n, Site n → ℝ}
    (hf : ∀ᶠ n in atTop, Plateau (f n)) (hc : Insertions m t C R f)
    {two four : D.laplace} (h₂ : Matches A m t f 2 two) (h₄ : Matches A m t f 4 four) :
    (A.result.W four.val).re - 3*(A.result.W two.val).re^2 ≤ -12*t ∧ -12*t < 0 := by
  refine ⟨le_of_tendsto ((moments A h₄).sub (((moments A h₂).pow 2).const_mul 3)) ?_,
    mul_neg_of_neg_of_pos (by norm_num) ht⟩
  filter_upwards [(hf.and hc).filter_mono (refines atTop)] with n hn
  exact QuarticLattice.uniform hm hn.1 ht hC hR small hn.2

variable [IsTopologicalAddGroup V] (M : Model A.result.core)

/-- One common cluster point. M can always be taken to be A.result.space,
the completion of the positive form modulo null vectors. -/
theorem reconstruct (b : Boundary L) (hd : 0 < Δ) (dec : Clustering A L Δ)
    (hm : 0 < m) (ht : 0 < t) (hC : 0 ≤ C) (hR : 0 ≤ R) (small : 3*C*R^2*t ≤ 12)
    {f : ∀ n, Site n → ℝ} (hf : ∀ᶠ n in atTop, Plateau (f n))
    (hc : Insertions m t C R f) {two four : D.laplace}
    (h₂ : Matches A m t f 2 two) (h₄ : Matches A m t f 4 four) :
    (A.result.W four.val).re - 3*(A.result.W two.val).re^2 < 0 ∧
    ∃ U : Stone.Flow M.F,
      IsSelfAdjoint (Stone.generator U) ∧
      (∀ x : (Stone.generator U).domain, 0 ≤ (⟪x.val,Stone.generator U x⟫_ℂ).re) ∧
      (∀ s, U.U s (M.j D.empty.val) = M.j D.empty.val) ∧
      (∀ x, (x,0) ∈ (Stone.generator U).graph → ∃ a : ℂ, x = a • M.j D.empty.val) ∧
      (∀ r ∈ Ioo 0 Δ, (r:ℂ) ∉ EuclideanGap.spectrum (Stone.generator U)) ∧
      (∀ u v : V, ∀ s, Tendsto (fun y => correlator (A.regular L) u v y s) (𝓝[>] 0)
        (𝓝 ⟪M.j u,U.U s (M.j v)⟫_ℂ)) := by
  have a := strict A hm ht hC hR small hf hc h₂ h₄
  let T := A.regular L
  have reg : Boundary T := ⟨b.cont,b.slope⟩
  have d := decay A L dec
  obtain ⟨U,hU⟩ := T.evolution M
  refine ⟨a.1.trans_lt a.2,U,Stone.self_adjoint U,positive T M hU,
    fun s => by rw [hU]; exact congrArg M.j (T.vacuum s),?_,
    fun _ hr => gap T M reg d hU hr,?_⟩
  · intro x hx
    let Ω := M.j D.empty.val
    let c := ⟪Ω,x⟫_ℂ
    have u : ⟪Ω,Ω⟫_ℂ = 1 := A.result.unit M
    have h := form T M reg d hU hx
    rw [inner_zero_right,Complex.zero_re] at h
    have v : ‖x‖^2 - ‖c‖^2 ≤ 0 := nonpos_of_mul_nonpos_right h hd
    have q : ‖x - c • Ω‖^2 = ‖x‖^2 - ‖c‖^2 := by
      have e : ⟪x,Ω⟫_ℂ = starRingEnd ℂ c := inner_conj_symm _ _ |>.symm
      have j : ⟪x - c • Ω,x - c • Ω⟫_ℂ = ⟪x,x⟫_ℂ - (‖c‖:ℂ)^2 := by
        rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
          inner_sub_right,inner_smul_right,e,u,mul_one,show ⟪Ω,x⟫_ℂ = c from rfl,
          sub_self,mul_zero,sub_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      simpa [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using congrArg Complex.re j
    refine ⟨c,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    nlinarith only [q,v,sq_nonneg ‖x - c • Ω‖]
  · intro u v s
    have k := (velocity T M reg v).continuousWithinAt.mono
      (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
    rw [ContinuousWithinAt,SchwingerMass.zero] at k
    have z := ((U.U s).continuous.tendsto _).comp k
    have r := (tendsto_const_nhds (x := M.j u)).inner (𝕜 := ℂ) z
    simpa only [Function.comp_def,hU,A.result.gram,correlator,T] using! r

end
end FromAxioms.QuarticLimit
