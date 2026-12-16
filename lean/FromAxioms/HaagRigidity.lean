import FromAxioms.LocalVacuumCyclicity
import FromAxioms.SpacelikeModes

/-!
# Rigidity of a scalar field related at one time to a free field

Use equal-time fields and their normal derivatives on an invariant
inner-product domain. The time-zero two-point kernel is obtained from
limits of equal-time smearings at separated points. Covariance determines
it at all spacelike points. A spectral argument then tests the current
J(f) = Φ((□ + m²) f) on the vacuum. No unitary equivalence of time
evolutions, locality of a point field or vacuum cyclicity at a point
is assumed. The test-space Cauchy decomposition is explicit.
-/
namespace FromAxioms.HaagRigidity
noncomputable section
open Filter Topology MeasureTheory TranslationSpectrum LocalVacuumCyclicity
  SpinFrame SpinStatistics Matrix
open scoped InnerProductSpace

variable {H E E₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]

section Translations
variable (D : Data Four H) (L : Bool → StrongDual ℝ Four)

theorem propagate_at (pos : Spectrum D L) (b : Bool) (x : H) (l : StrongDual ℂ H)
    (t₀ : ℝ) (h : ∀ᶠ t : ℝ in 𝓝 t₀, l (D.T (t • L b) x) = 0) :
    l x = 0 := by
  have e (t : ℝ) :
      D.T (t • L b) (D.T (t₀ • L b) x) = D.T ((t+t₀) • L b) x := by rw [add_smul,D.add]
  have k : Tendsto (fun t : ℝ => t + t₀) (𝓝 0) (𝓝 t₀) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).add_const t₀
  have ht := propagate D L pos b (D.T (t₀ • L b) x) l (by
    filter_upwards [k.eventually h] with t ht
    rwa [e]) (-t₀)
  rwa [e,neg_add_cancel,zero_smul,D.zero] at ht

/-- The two timelike directions (2,1) and (2,−1) give time shift
2(t+u) and spatial shift t−u. The required separation is open. -/
def margin (t u : ℝ) := t-u-2*|t+u|

theorem spectral_zero (pos : Spectrum D L) (x : H) (R : ℝ)
    (far : ∀ t u, R < margin t u → ⟪x, D.T (t • L true + u • L false) x⟫_ℂ = 0) :
    x = 0 := by
  let N := |R|+1
  have h : R < margin N (-N) := by
    simp only [margin,add_neg_cancel,abs_zero,mul_zero,sub_zero]
    unfold N
    linarith [le_abs_self R,abs_nonneg R]
  have hu : ∀ᶠ u in 𝓝 (-N), R < margin N u :=
    (show Continuous (margin N) by unfold margin; fun_prop).continuousAt.eventually (lt_mem_nhds h)
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  apply propagate_at D L pos false x (innerSL ℂ x) (-N)
  filter_upwards [hu] with u hu
  apply propagate_at D L pos true (D.T (u • L false) x) (innerSL ℂ x) N
  have ht : ∀ᶠ t in 𝓝 N, R < margin t u :=
    (show Continuous (fun t => margin t u) by unfold margin; fun_prop).continuousAt.eventually
      (lt_mem_nhds hu)
  filter_upwards [ht] with t ht
  exact (D.add _ _ x) ▸ far t u ht

end Translations

/-- Equal-time probes can be a sequence approaching two distinct
spatial points. They need not converge as vectors. -/
structure Kernel {Q : Type*} (state : E) (q : Q → Module.End ℂ E)
    (probe : ℝ → ℕ → Q × Q) where
  W : Four → ℂ
  scalar : ∀ A : Spinor, ∀ y, 0 < SpinStatistics.interval y → W (matrix A *ᵥ y) = W y
  time_zero : ∀ r, 0 < r → Tendsto
    (fun n => ⟪q (probe r n).1 state, q (probe r n).2 state⟫_ℂ)
    atTop (𝓝 (W (MassiveModes.axis r)))

variable {Q : Type*} {Ω : E} {Ω₀ : E₀} {q : Q → Module.End ℂ E}
  {q₀ : Q → Module.End ℂ E₀} {probe : ℝ → ℕ → Q × Q}

theorem spacelike_equality (U : E ≃ₗᵢ[ℂ] E₀) (vac : U Ω = Ω₀)
    (equal : ∀ a x, U (q a x) = q₀ a (U x))
    (K : Kernel Ω q probe) (K₀ : Kernel Ω₀ q₀ probe) :
    Set.EqOn K.W K₀.W {y | 0 < SpinStatistics.interval y} := by
  intro y hy
  obtain ⟨A,hA⟩ := SpacelikeModes.align y hy
  let r := Real.sqrt (SpinStatistics.interval y)
  have hr : 0 < r := Real.sqrt_pos.mpr hy
  have he : K.W (MassiveModes.axis r) = K₀.W (MassiveModes.axis r) := by
    refine tendsto_nhds_unique ((K.time_zero r hr).congr' ?_) (K₀.time_zero r hr)
    filter_upwards with n
    rw [← U.inner_map_map,equal,equal,vac]
  have haxis : 0 < SpinStatistics.interval (MassiveModes.axis r) := by
    change 0 < -(0:ℝ)^2 + 0^2 + 0^2 + r^2
    simpa using sq_pos_of_pos hr
  exact (congrArg K.W hA).symm.trans ((K.scalar A _ haxis).trans
    (he.trans ((K₀.scalar A _ haxis).symm.trans (congrArg K₀.W hA))))


/-- Symmetry allows separation even when the current need not extend
to a bounded operator on the completed space. -/
theorem separate {J : Type*} (B : J → Module.End ℂ E) (A : Module.End ℂ E)
    (cyclic : CyclicIsometry.Total (fun i => B i Ω))
    (comm : ∀ i, Commute A (B i)) (symm : ∀ x y, ⟪x,A y⟫_ℂ = ⟪A x,y⟫_ℂ)
    (kill : A Ω = 0) : A = 0 := by
  apply LinearMap.ext
  intro v
  apply cyclic
  intro i
  have h : A (B i Ω) = B i (A Ω) := LinearMap.congr_fun (comm i).eq Ω
  rw [symm,h,kill,map_zero,inner_zero_left]

variable {T R : Type*} [AddCommGroup T] [Module ℝ T]

/-- A test-space Cauchy identity at the given mass. Here embed lifts an
ordinary source test and box applies the d'Alembertian to it. Initial
value and derivative smearings are allowed in the enlarged test space. -/
structure Cauchy (T R Q : Type*) [AddCommGroup T] [Module ℝ T] (m : ℝ) where
  embed : R → T
  box : R → T
  value : Q → T
  velocity : Q → T
  reduce : ∀ f : T, ∃ (g : R) (a b : Q),
    f = (box g + m^2 • embed g) + value a + velocity b

variable {m : ℝ} (C : Cauchy T R Q m)

def kg (g : R) := C.box g + m^2 • C.embed g

/-- Restriction of the two-point distribution to widely separated
supports. The test weight and clearance depend on the geometry of the
smearings and are the same in both theories. -/
def FarPairing (D : Data Four H) (L : Bool → StrongDual ℝ Four)
    (j : E →ₗᵢ[ℂ] H) (Ω : E) (Φ : T →ₗ[ℝ] Module.End ℂ E) (W : Four → ℂ)
    (radius : R → ℝ) (weight : R → ℝ → ℝ → Four → ℂ) : Prop :=
  ∀ g t u, radius g < margin t u →
    let v := j (Φ (kg C g) Ω)
    ⟪v, D.T (t • L true + u • L false) v⟫_ℂ =
      ∫ p in {p | 0 < SpinStatistics.interval p}, weight g t u p * W p

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

theorem rigidity {J : Type*} (D : Data Four H) (D₀ : Data Four H₀)
    (L : Bool → StrongDual ℝ Four) (pos : Spectrum D L)
    (j : E →ₗᵢ[ℂ] H) (j₀ : E₀ →ₗᵢ[ℂ] H₀)
    (Φ : T →ₗ[ℝ] Module.End ℂ E) (Φ₀ : T →ₗ[ℝ] Module.End ℂ E₀)
    (free : ∀ g, Φ₀ (kg C g) = 0)
    (U : E ≃ₗᵢ[ℂ] E₀) (vac : U Ω = Ω₀)
    (equal : ∀ a x, U (Φ (C.value a) x) = Φ₀ (C.value a) (U x))
    (velocity : ∀ b x, U (Φ (C.velocity b) x) = Φ₀ (C.velocity b) (U x))
    (K : Kernel Ω (fun a => Φ (C.value a)) probe)
    (K₀ : Kernel Ω₀ (fun a => Φ₀ (C.value a)) probe)
    (radius : R → ℝ) (weight : R → ℝ → ℝ → Four → ℂ)
    (test : FarPairing C D L j Ω Φ K.W radius weight)
    (test₀ : FarPairing C D₀ L j₀ Ω₀ Φ₀ K₀.W radius weight)
    (B : R → J → Module.End ℂ E)
    (cyclic : ∀ g, CyclicIsometry.Total (fun i => B g i Ω))
    (comm : ∀ g i, Commute (Φ (kg C g)) (B g i))
    (hermitian : ∀ f x y, ⟪x,Φ f y⟫_ℂ = ⟪Φ f x,y⟫_ℂ) :
    (∀ g, Φ (kg C g) = 0) ∧ ∀ f x, U (Φ f x) = Φ₀ f (U x) := by
  have agree := spacelike_equality U vac equal K K₀
  have law (g : R) : Φ (kg C g) = 0 := by
    apply separate (B g) _ (cyclic g) (comm g) (hermitian _)
    apply j.injective
    rw [map_zero]
    apply spectral_zero D L pos _ (radius g)
    intro t u h
    refine (test g t u h).trans ?_
    have eq := test₀ g t u h
    dsimp only at eq
    rw [free,LinearMap.zero_apply,map_zero,inner_zero_left] at eq
    rw [eq]
    apply setIntegral_congr_fun
    · exact isOpen_lt continuous_const
        (show Continuous SpinStatistics.interval by unfold SpinStatistics.interval; fun_prop)
        |>.measurableSet
    · intro p hp
      exact congrArg (weight g t u p * ·) (agree hp)
  refine ⟨law,fun f x => ?_⟩
  obtain ⟨g,a,b,rfl⟩ := C.reduce f
  change U (Φ (kg C g + C.value a + C.velocity b) x) =
    Φ₀ (kg C g + C.value a + C.velocity b) (U x)
  simp only [map_add,law,free,zero_add,LinearMap.add_apply,equal,velocity]

end
end FromAxioms.HaagRigidity
