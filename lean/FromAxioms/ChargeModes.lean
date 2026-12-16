import FromAxioms.PhaseCharge

/-!
# Charge on tensor products and conjugate modes

The representation convention is U(t) = exp(i t Q). Work on an
invariant inner product domain, which need not be complete. It is enough
to differentiate the group action separately on each vector.
-/

namespace FromAxioms.PhaseCharge
noncomputable section
open scoped TensorProduct InnerProductSpace ComplexConjugate
open TensorProduct
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def Generates (U : ℝ → Module.End ℂ V) (Q : Module.End ℂ V) :=
  U 0 = 1 ∧ ∀ v, HasDerivAt (fun t => U t v) (Complex.I • Q v) 0

def joint (Q : Module.End ℂ V) (R : Module.End ℂ W) : Module.End ℂ (V ⊗[ℂ] W) :=
  TensorProduct.map Q (1 : Module.End ℂ W) + TensorProduct.map (1 : Module.End ℂ V) R

private theorem bilinear_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : V →ₗ[ℂ] W →ₗ[ℂ] H) (hp : ∀ a b, ‖p a b‖ = ‖a‖ * ‖b‖)
    {x : ℝ → V} {y : ℝ → W} {u : V} {v : W}
    (hx : HasDerivAt x u 0) (hy : HasDerivAt y v 0) :
    HasDerivAt (fun t => p (x t) (y t)) (p u (y 0) + p (x 0) v) 0 := by
  let P : V →ₗ[ℝ] W →ₗ[ℝ] H :=
    LinearMap.mk₂ ℝ (fun a b => p a b)
      (fun a b c => by rw [map_add,LinearMap.add_apply])
      (fun r a b => by rw [← Complex.coe_smul,map_smul,LinearMap.smul_apply,Complex.coe_smul])
      (fun a b c => map_add _ _ _)
      (fun r a b => by rw [← Complex.coe_smul,map_smul,Complex.coe_smul])
  let B := P.mkContinuous₂ 1 (fun a b => by
    change ‖p a b‖ ≤ _
    rw [hp,one_mul])
  exact (B.hasFDerivAt.comp_hasDerivAt 0 hx).clm_apply hy

/-- Differentiating the tensor action forces the sum of the two
charge operators, including on entangled vectors. -/
theorem tensor {U : ℝ → Module.End ℂ V} {S : ℝ → Module.End ℂ W}
    {Q : Module.End ℂ V} {R : Module.End ℂ W} (hu : Generates U Q) (hs : Generates S R) :
    Generates (fun t => TensorProduct.map (U t) (S t)) (joint Q R) := by
  constructor
  · dsimp only
    rw [hu.1,hs.1]
    ext
    simp
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simpa using (hasDerivAt_const (0:ℝ) (0 : V ⊗[ℂ] W))
  | tmul x y =>
    simp only [joint,LinearMap.add_apply,map_tmul,Module.End.one_apply,smul_add]
    simpa only [TensorProduct.mk_apply,hu.1,hs.1,Module.End.one_apply,tmul_smul,smul_tmul'] using!
      bilinear_rate (TensorProduct.mk ℂ V W) (norm_tmul (𝕜 := ℂ)) (hu.2 x) (hs.2 y)
  | add x y hx hy =>
    simp only [map_add,smul_add]
    exact hx.add hy

theorem add_eigenvalues {Q : Module.End ℂ V} {R : Module.End ℂ W}
    {x : V} {y : W} {q r : ℝ} (hx : Q x = (q:ℂ) • x) (hy : R y = (r:ℂ) • y) :
    joint Q R (x ⊗ₜ[ℂ] y) = ((q+r:ℝ):ℂ) • (x ⊗ₜ[ℂ] y) := by
  simp only [joint,LinearMap.add_apply,map_tmul,Module.End.one_apply,hx,hy,
    Complex.ofReal_add,add_smul,tmul_smul,smul_tmul']

/-- Evaluate the generator on a one-dimensional phase orbit. -/
theorem Generates.character {U : ℝ → Module.End ℂ V} {Q : Module.End ℂ V}
    (hu : Generates U Q) (x : V) (q : ℝ) (h : ∀ t, U t x = phase q t • x) :
    Q x = (q:ℂ) • x := by
  have d := hu.2 x
  simp_rw [h] at d
  have e := d.unique ((phase_rate q).smul_const x)
  apply smul_right_injective V Complex.I_ne_zero
  dsimp only
  rw [e,smul_smul]

theorem conjugate (q t : ℝ) : conj (phase (-q) t) = phase q t := by
  simp [phase,Complex.real_smul,← Complex.exp_conj]

/-- The mode F has field weight -q. Adjointness on the common domain
and unitarity force the opposite transformation law for G. Acting on an
invariant vacuum gives the two charge equations, which describe eigenvectors
whenever the corresponding mode creates a nonzero state. -/
theorem opposite {U : ℝ → V ≃ₗᵢ[ℂ] V} {Q F G : Module.End ℂ V} {q : ℝ} {Ω : V}
    (hu : Generates (fun t => (U t).toLinearEquiv.toLinearMap) Q)
    (vac : ∀ t, U t Ω = Ω) (adj : ∀ x y, ⟪F x,y⟫_ℂ = ⟪x,G y⟫_ℂ)
    (field : ∀ t x, U t (F x) = phase (-q) t • F (U t x)) :
    (∀ t y, U t (G y) = phase q t • G (U t y)) ∧
    Q (F Ω) = -(q:ℂ) • F Ω ∧ Q (G Ω) = (q:ℂ) • G Ω := by
  have h : ∀ t y, U t (G y) = phase q t • G (U t y) := by
    intro t y
    apply ext_inner_left ℂ
    intro v
    obtain ⟨x,rfl⟩ := (U t).surjective v
    calc
      _ = ⟪x,G y⟫_ℂ := (U t).inner_map_map _ _
      _ = ⟪F x,y⟫_ℂ := (adj x y).symm
      _ = ⟪U t (F x),U t y⟫_ℂ := ((U t).inner_map_map _ _).symm
      _ = _ := by rw [field,inner_smul_left,inner_smul_right,adj,conjugate]
  refine ⟨h,?_,hu.character _ q (fun t => ?_)⟩
  · rw [← Complex.ofReal_neg]
    apply hu.character
    intro t
    exact (field t Ω).trans (by rw [vac])
  · exact (h t Ω).trans (by rw [vac])

end
end FromAxioms.PhaseCharge
