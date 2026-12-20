import math.RelationalTime

/-!
# Synthesizing a scalar Jacobi evolution from a probability curve

Use only the measured ratio x = B/A as a coordinate. Write y(x) = 1/A.
The inferred time has derivative 1/y² and the tidal term is y³ y''.
A positive, twice continuously differentiable graph with the two launch
conditions admits a unitary realization on every smaller interval about 0.
-/

namespace Theory.JacobiEvolution.Relational
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

/-- The horizontal variable is the observed ratio, with no prior time label. -/
def duration (y : ℝ → ℝ) (x : ℝ) := ∫ u in (0:ℝ)..x, 1 / y u ^ 2

def coefficient (y : ℝ → ℝ) (x : ℝ) := y x ^ 3 * deriv (deriv y) x

structure Graph (I : Set ℝ) (y : ℝ → ℝ) : Prop where
  domain : IsOpen I
  interval : Convex ℝ I
  launch : 0 ∈ I
  positive : ∀ x ∈ I, 0 < y x
  first : ∀ x ∈ I, DifferentiableAt ℝ y x
  second : ∀ x ∈ I, DifferentiableAt ℝ (deriv y) x
  smooth : ContinuousOn (deriv (deriv y)) I
  height : y 0 = 1
  slope : deriv y 0 = 0

namespace Graph
variable {I : Set ℝ} {y : ℝ → ℝ} (h : Graph I y)
include h

theorem continuous : ContinuousOn y I :=
  fun x hx => (h.first x hx).continuousAt.continuousWithinAt

theorem rate {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (duration y) (1 / y x ^ 2) x := by
  have c : ContinuousOn (fun u => 1 / y u ^ 2) I :=
    continuousOn_const.div (h.continuous.pow 2) (fun u hu => pow_ne_zero 2 (h.positive u hu).ne')
  have sub := h.interval.isPreconnected.ordConnected.uIcc_subset h.launch hx
  exact intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter h.domain _ hx) (h.domain.continuousOn_iff.mp c hx)

theorem increasing : StrictMonoOn (duration y) I := by
  apply strictMonoOn_of_deriv_pos h.interval
    (fun _ hx => (h.rate hx).continuousAt.continuousWithinAt)
  intro x hx
  have m := interior_subset hx
  rw [(h.rate m).deriv]
  exact one_div_pos.mpr (sq_pos_of_ne_zero (h.positive x m).ne')

/-- Extend the inferred coefficient off the observation interval.
Nothing outside the interval is claimed to be determined. -/
theorem extension {S : Set ℝ} (compact : IsCompact S) (sub : S ⊆ I) :
    ∃ F : Tidal 1, ∀ x ∈ S, F.K (duration y x) 0 0 = coefficient y x := by
  have t : ContinuousOn (duration y) S :=
    fun _ hx => (h.rate (sub hx)).continuousAt.continuousWithinAt
  have k : ContinuousOn (coefficient y) S :=
    ((h.continuous.pow 3).mul h.smooth).mono sub
  let := isCompact_iff_compactSpace.mp compact
  have embed := t.domRestrict.isClosedEmbedding (h.increasing.injOn.mono sub).injective
  obtain ⟨g,e⟩ := ContinuousMap.exists_extension' embed
    (⟨_,k.domRestrict⟩ : C(S,ℝ))
  let F : Tidal 1 := ⟨fun t => Matrix.of fun _ _ => g t,
    continuous_matrix (fun _ _ => g.continuous),fun _ => rfl⟩
  exact ⟨F,fun x hx => congrFun e ⟨x,hx⟩⟩

omit h in
private theorem linear {J : Set ℝ} (o : IsOpen J) (c : Convex ℝ J) (z : 0 ∈ J)
    {f : ℝ → ℝ} {a : ℝ} (r : ∀ x ∈ J, HasDerivAt f a x) :
    EqOn f (fun x => f 0 + x*a) J := by
  have dr (x : ℝ) : HasDerivAt (fun u => f 0 + u*a) a x := by
    simpa using (((hasDerivAt_id' x).mul_const a).const_add (f 0))
  apply o.eqOn_of_deriv_eq c.isPreconnected
    (fun x hx => (r x hx).differentiableAt.differentiableWithinAt)
    (fun x _ => (dr x).differentiableAt.differentiableWithinAt) _ z
  · simp
  · exact fun x hx => (r x hx).deriv.trans (dr x).deriv.symm

/-- In the observable coordinate, multiplying any predicted Jacobi
solution by y makes it affine. -/
theorem column {J : Set ℝ} (o : IsOpen J) (c : Convex ℝ J) (z : 0 ∈ J)
    (sub : J ⊆ I) (F : Tidal 1)
    (fit : ∀ x ∈ J, F.K (duration y x) 0 0 = coefficient y x)
    (d : Data 1) (x : ℝ) (hx : x ∈ J) :
    y x * JacobiEvolution.J F.K 0 d (duration y x) 0 0 =
      d.1 0 0 + x * d.2 0 0 := by
  let X := fun t => JacobiEvolution.J F.K 0 d t 0 0
  let W := fun t => V F.K 0 d t 0 0
  let U := X ∘ duration y
  let V₁ := W ∘ duration y
  have du (r : ℝ) (m : r ∈ J) : HasDerivAt U (V₁ r * (1 / y r ^ 2)) r := by
    have p : HasDerivAt X (W (duration y r)) (duration y r) :=
      (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp
        (deviation F.cont 0 d (duration y r)).velocity 0 0
    exact p.comp r (h.rate (sub m))
  have dv (r : ℝ) (m : r ∈ J) :
      HasDerivAt V₁ (-(coefficient y r * U r) * (1 / y r ^ 2)) r := by
    have p : HasDerivAt W (-(coefficient y r * U r)) (duration y r) := by
      have a := (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp
        (deviation F.cont 0 d (duration y r)).law 0 0
      simpa [W,U,X,Matrix.mul_apply,fit r m] using a
    exact p.comp r (h.rate (sub m))
  let slope := fun r => deriv y r * U r + V₁ r / y r
  have ds (r : ℝ) (m : r ∈ J) : HasDerivAt slope 0 r := by
    have nz := (h.positive r (sub m)).ne'
    apply ((((h.second r (sub m)).hasDerivAt.mul (du r m)).add
      ((dv r m).div (h.first r (sub m)).hasDerivAt nz))).congr_deriv
    unfold coefficient
    field_simp
    ring
  have zero : duration y 0 = 0 := by simp [duration]
  have init : slope 0 = d.2 0 0 := by
    simp [slope,h.slope,h.height,V₁,W,zero,V,initial F.cont]
  have line (r : ℝ) (m : r ∈ J) :
      HasDerivAt (fun u => y u * U u) (d.2 0 0) r := by
    have e : slope r = d.2 0 0 := by simpa [init] using (linear o c z ds m)
    apply (((h.first r (sub m)).hasDerivAt.mul (du r m))).congr_deriv
    apply Eq.trans _ e
    unfold slope
    have nz := (h.positive r (sub m)).ne'
    field_simp
  have eq := linear o c z line hx
  simpa [U,X,h.height,zero,JacobiEvolution.J,initial F.cont] using eq

theorem predict {J : Set ℝ} (o : IsOpen J) (c : Convex ℝ J) (z : 0 ∈ J)
    (sub : J ⊆ I) (F : Tidal 1)
    (fit : ∀ x ∈ J, F.K (duration y x) 0 0 = coefficient y x)
    {x : ℝ} (hx : x ∈ J) :
    sample F 0 (duration y x) = encode (1/y x) (x/y x) := by
  have col := h.column o c z sub F fit
  have nz := (h.positive x (sub hx)).ne'
  rw [sample_eq]
  congr 1
  · apply (eq_div_iff nz).mpr
    rw [mul_comm]
    simpa [A] using col (1,0) x hx
  · apply (eq_div_iff nz).mpr
    rw [mul_comm]
    simpa [B] using col (0,1) x hx

/-- Construct a normalized wave-packet experiment on any relatively
compact open subinterval containing the launch. -/
theorem realize {a b : ℝ} (ab : 0 ∈ Ioo a b) (sub : Icc a b ⊆ I) :
    ∃ F : Tidal 1, ∀ x ∈ Ioo a b,
      F.K (duration y x) 0 0 = coefficient y x ∧
      sample F 0 (duration y x) = encode (1/y x) (x/y x) := by
  obtain ⟨F,fit⟩ := h.extension isCompact_Icc sub
  have s : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans sub
  have k := fun r (hr : r ∈ Ioo a b) => fit r (Ioo_subset_Icc_self hr)
  exact ⟨F,fun x hx => ⟨k x hx,h.predict isOpen_Ioo (convex_Ioo a b) ab s F k hx⟩⟩

end Graph
end
end Theory.JacobiEvolution.Relational
