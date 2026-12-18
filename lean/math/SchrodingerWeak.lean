import math.SchrodingerVectors
import math.StoneConverse

/-!
# Schrödinger's equation for every initial vector

An unbounded generator cannot be applied to every vector. Move it to
a test vector in its domain. The resulting scalar differential equations
have a unique continuous solution for every initial vector. This also
characterizes exactly when that solution has a strong derivative.
-/
namespace Theory.SchrodingerMath
noncomputable section
open Complex Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Test against fixed vectors from the domain. Only the scalar
coefficients are required to be differentiable. -/
structure Weak (A : E →ₗ.[ℂ] E) (ψ : ℝ → E) : Prop where
  continuous : Continuous ψ
  scalar : ∀ (y : A.domain) (t : ℝ),
    HasDerivAt (fun s => ⟪y.val, ψ s⟫_ℂ) (-I * ⟪A y, ψ t⟫_ℂ) t

/-- A moving test vector is allowed. Split the difference quotient at
the frozen test, whose scalar derivative is known. -/
theorem moving_test {φ ψ : ℝ → E} {t : ℝ} {v : E} {z : ℂ}
    (hp : HasDerivAt φ v t) (hq : ContinuousAt ψ t)
    (h : HasDerivAt (fun s => ⟪φ t, ψ s⟫_ℂ) z t) :
    HasDerivAt (fun s => ⟪φ s, ψ s⟫_ℂ) (⟪v, ψ t⟫_ℂ + z) t := by
  have ht : Tendsto (fun r : ℝ => ψ (t+r)) (𝓝[≠] 0) (𝓝 (ψ t)) := by
    have he : ContinuousAt (fun r : ℝ => ψ (t+r)) 0 :=
      ContinuousAt.comp_of_eq hq (continuousAt_const.add continuousAt_id) (add_zero t)
    simpa only [add_zero] using (he.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[≠] (0:ℝ)) _)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsum := (hp.tendsto_slope_zero.inner (𝕜 := ℂ) ht).add h.tendsto_slope_zero
  refine hsum.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,← Complex.real_smul,inner_sub_left,← smul_add]
  congr 1
  abel

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem weak_orbit (F : Stone.Flow E) (x : E) :
    Weak (Stone.generator F) (fun t => F.U t x) where
  continuous := F.strong x
  scalar := by
    intro y t
    have d : HasDerivAt (fun s => F.U (-s) y.val) (I • F.U (-t) (Stone.generator F y)) t := by
      simpa only [Function.comp_def,one_smul,neg_smul,neg_neg] using
        (Stone.schrodinger F y (-t)).scomp t (hasDerivAt_id' t).neg
    simp only [Stone.move F]
    simpa only [inner_smul_left,Complex.conj_I,inner_zero_right,add_zero,zero_add] using
      d.inner ℂ (hasDerivAt_const t x)

omit [CompleteSpace E] in
/-- Testing on any dense invariant family inside the domain suffices.
No assumption on approximation in the graph norm is necessary. -/
theorem dense_tests {D : Type*} (F : Stone.Flow E) (T B : D → E)
    (dense : DenseRange T) (action : ∀ x, (T x,B x) ∈ (Stone.generator F).graph)
    (invariant : ∀ x t, ∃ y, T y = F.U t (T x)) {ψ : ℝ → E} (hc : Continuous ψ)
    (hd : ∀ x t, HasDerivAt (fun s => ⟪T x,ψ s⟫_ℂ) (-I * ⟪B x,ψ t⟫_ℂ) t) :
    ∀ t, ψ t = F.U t (ψ 0) := by
  have coeff (x : D) (t : ℝ) : ⟪F.U t (T x),ψ t⟫_ℂ = ⟪T x,ψ 0⟫_ℂ := by
    have h (s : ℝ) : HasDerivAt (fun r => ⟪F.U r (T x),ψ r⟫_ℂ) 0 s := by
      obtain ⟨y,hy⟩ := invariant x s
      let z : (Stone.generator F).domain := ⟨T x,LinearPMap.mem_domain_of_mem_graph (action x)⟩
      have eq : B y = F.U s (Stone.generator F z) := by
        rw [← Stone.commute]
        exact (Stone.generator F).mem_graph_snd_inj (action y) ((Stone.generator F).mem_graph _) hy
      have d := hd y s
      rw [hy,eq] at d
      refine (moving_test (Stone.schrodinger F z s) hc.continuousAt d).congr_deriv ?_
      simp [inner_smul_left]
    rw [is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) t 0,F.zero]
  intro t
  apply ext_inner_left ℂ
  intro z
  obtain ⟨y,rfl⟩ := (F.U t).surjective z
  rw [LinearIsometryEquiv.inner_map_map]
  exact dense.induction_on y
    (p := fun u => ⟪F.U t u,ψ t⟫_ℂ = ⟪u,ψ 0⟫_ℂ)
    (isClosed_eq ((F.U t).continuous.inner continuous_const) (continuous_id.inner continuous_const))
    (fun x => coeff x t)

/-- Pairing with all domain vectors is equivalent to the orbit law. -/
theorem weak_iff_orbit (F : Stone.Flow E) (ψ : ℝ → E) :
    Weak (Stone.generator F) ψ ↔ ∀ t, ψ t = F.U t (ψ 0) := by
  constructor
  · intro hw
    apply dense_tests F (fun x : (Stone.generator F).domain => x.val)
      (fun x => Stone.generator F x) _ (Stone.generator F).mem_graph _ hw.continuous hw.scalar
    · exact (Stone.dense F).mono fun x hx => ⟨⟨x,hx⟩,rfl⟩
    · exact fun x t => ⟨⟨_,Stone.invariant F x t⟩,rfl⟩
  · intro h
    exact (funext h).symm ▸ weak_orbit F (ψ 0)

/-- No boundedness, eigenbasis or finite dimension. Every self-adjoint
operator has a unique strong solution for every vector in its domain. -/
theorem selfAdjoint_strong {A : E →ₗ.[ℂ] E} (ha : IsSelfAdjoint A) (x : A.domain) :
    ∃! ψ : ℝ → A.domain, ψ 0 = x ∧ Strong A ψ := by
  obtain ⟨F,rfl,_⟩ := (StoneConverse.stone_iff A).mp ha
  exact (strong_initial_value F).2.2.1 x

/-- A unique weak solution exists for every initial vector. At every
parameter value it is differentiable exactly for initial data in
the domain. Its norm is constant on the whole real line. -/
theorem selfAdjoint_weak {A : E →ₗ.[ℂ] E} (ha : IsSelfAdjoint A) (x : E) :
    (∃! ψ : ℝ → E, ψ 0 = x ∧ Weak A ψ) ∧
      ∀ ψ : ℝ → E, ψ 0 = x → Weak A ψ → ∀ t, ‖ψ t‖ = ‖x‖ ∧
        (DifferentiableAt ℝ ψ t ↔ x ∈ A.domain) := by
  obtain ⟨F,rfl,_⟩ := (StoneConverse.stone_iff A).mp ha
  have eq (ψ : ℝ → E) (hz : ψ 0 = x) (h : Weak (Stone.generator F) ψ) :
      ψ = fun t => F.U t x := by
    have g := (weak_iff_orbit F ψ).mp h
    rw [hz] at g
    exact funext g
  refine ⟨⟨_,⟨F.zero x, weak_orbit F x⟩,fun ψ h => eq ψ h.1 h.2⟩,?_⟩
  intro ψ hz hw t
  rw [eq ψ hz hw]
  exact ⟨(F.U t).norm_map x,(Stone.domain_iff F x t).symm⟩

end
end Theory.SchrodingerMath
