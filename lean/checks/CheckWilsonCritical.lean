import math.WilsonCritical

set_option autoImplicit false
open Filter Topology MeasureTheory Theory Theory.WilsonLocal Theory.WilsonInfinite
  Theory.WilsonVacuum Theory.SpecialColour Theory.WilsonStrongCoupling Theory.WilsonCritical
open Theory.WilsonFlow (Flow)
open Theory.WilsonComb (Base)
open Theory.PositiveHeat (GeneratesOn)
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius

/-! The definitions behind the statements, written out, and tests of the hypotheses. -/

/-- The spatial links at time 0. -/
example (e : Cell) : Base e ↔ e.1 0 = 0 ∧ e.2 ≠ 0 := Iff.rfl

/-- One step in time. -/
example {G : Type} (x : Cell → G) (e : Cell) :
    shift (unit 0) x e = x (e.1 + Pi.single 0 1,e.2) := rfl

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : WilsonTransfer.Colour G N)

/-- A flow is a one-parameter subgroup with a nonzero velocity X in the representation. -/
example : Nonempty (Flow R) ↔ ∃ (γ : ℝ → G) (X : Matrix N N ℂ) (C : ℝ),
    (∀ s t, γ (s+t) = γ s * γ t) ∧ X ≠ 0 ∧ ∀ t, ‖R.ρ (γ t) - 1 - t • X‖ ≤ C * t^2 :=
  ⟨fun ⟨Γ⟩ => ⟨Γ.path,Γ.X,Γ.bend,Γ.add,Γ.ne,Γ.expand⟩,
    fun ⟨γ,X,C,a,n,e⟩ => ⟨⟨γ,a,X,n,C,e⟩⟩⟩

/-- A finite group has no flow, so the theorems say nothing about finite groups. -/
theorem finite_none [Finite G] : IsEmpty (Flow R) := by
  refine ⟨fun Γ => Γ.ne ?_⟩
  have power (n : ℕ) (s : ℝ) : Γ.path (n * s) = Γ.path s ^ n := by
    induction n with
    | zero => simp [Γ.zero]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,Γ.add,ih,pow_succ]
  have still (t : ℝ) : Γ.path t = 1 := by
    have h : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have c := power (Nat.card G) (t / Nat.card G)
    rwa [mul_div_cancel₀ _ h,pow_card_eq_one'] at c
  have b := Γ.bend_nonneg
  by_contra z
  have p : 0 < ‖Γ.X‖ := norm_pos_iff.mpr z
  have q := Γ.expand (‖Γ.X‖ / (2 * (Γ.bend + 1)))
  have t0 : 0 < ‖Γ.X‖ / (2 * (Γ.bend + 1)) := by positivity
  rw [still,map_one,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos t0,sq,
    ← mul_assoc] at q
  have k := le_of_mul_le_mul_left (q.trans_eq (by ring :
    _ = ‖Γ.X‖ / (2 * (Γ.bend + 1)) * (Γ.bend * (‖Γ.X‖ / (2 * (Γ.bend + 1)))))) t0
  have e : Γ.bend * (‖Γ.X‖ / (2 * (Γ.bend + 1))) = ‖Γ.X‖ * (Γ.bend / (2 * (Γ.bend + 1))) := by ring
  have f : Γ.bend / (2 * (Γ.bend + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [e] at k
  exact absurd (k.trans_lt (mul_lt_of_lt_one_right p f)) (lt_irrefl _)

end

section
variable {n : ℕ} [NeZero n]

/-- **No gap is uniform in β.** For SU(n), n ≥ 2, no ε > 0 is a lower bound for the lattice mass at
all β > 0. -/
theorem no_uniform_gap (h : 2 ≤ n) : ¬∃ ε : ℝ, 0 < ε ∧ ∀ (β : ℝ) (P : Measure (Cell → SU n)),
    0 < β → Limit (defining n) (haar n) β P → ∀ {H : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {vec : HalfAlong (SU n) 0 →ₗ[ℂ] H}
      {T : H →L[ℂ] H}, RealizesAlong 0 P vec T →
        ∀ ψ, ⟪vec (oneAlong 0),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-ε) * ‖ψ‖ := by
  rintro ⟨ε,hε,g⟩
  obtain ⟨β₀,h0,k⟩ := special_critical h hε
  obtain ⟨P,l,H,_,_,_,vec,T,r⟩ := special_transfer (n := n) β₀ 0
  exact lt_irrefl ε (k β₀ P le_rfl l 0 r ε fun F _ o => g β₀ P h0 l r (vec F) o)

/-- **The lowest energy above the vacuum tends to zero as β → ∞.** Here A is the Hamiltonian with
T = e^(-A) on the physical states. -/
theorem energy_vanishes (h : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (β : ℝ) (P : Measure (Cell → SU n)), β₀ ≤ β →
      Limit (defining n) (haar n) β P → ∀ (a : Axis) {H : Type} [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [CompleteSpace H] {vec : HalfAlong (SU n) a →ₗ[ℂ] H}
        {T : H →L[ℂ] H}, RealizesAlong a P vec T → ∀ A : physical vec →ₗ.[ℂ] physical vec,
          GeneratesOn A T → ∀ m : ℝ, (∀ x y : physical vec, (x,y) ∈ A.graph →
            ⟪vec (oneAlong a),(x : H)⟫_ℂ = 0 → m * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) → m < ε := by
  obtain ⟨β₀,h0,k⟩ := special_critical h hε
  exact ⟨β₀,h0,fun β P hβ l a H _ _ _ vec T r A g m b =>
    k β P hβ l a r m fun F _ o => ((r.energy l g).2.2.2.1 m).mpr b (vec F) o⟩

end

/-- The hypotheses can be met, here for SU(3): at some β there are an infinite-volume limit and a
transfer operator whose lattice mass is less than 1/100. -/
example : ∃ (β : ℝ) (P : Measure (Cell → SU 3)) (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (vec : HalfAlong (SU 3) 0 →ₗ[ℂ] H)
    (T : H →L[ℂ] H), 0 < β ∧ Limit (defining 3) (haar 3) β P ∧ RealizesAlong 0 P vec T ∧
      ¬∀ ψ, ⟪vec (oneAlong 0),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-(1/100)) * ‖ψ‖ := by
  obtain ⟨β₀,h0,k⟩ := special_critical (n := 3) (by norm_num) (ε := 1/100) (by norm_num)
  obtain ⟨P,l,H,_,_,_,vec,T,r⟩ := special_transfer (n := 3) β₀ 0
  exact ⟨β₀,P,H,_,_,_,vec,T,h0,l,r,fun g =>
    lt_irrefl _ (k β₀ P le_rfl l 0 r (1/100) fun F _ o => g (vec F) o)⟩

#print axioms Theory.WilsonGaussian.quadratic
#print axioms Theory.WilsonGaussian.quartic
#print axioms Theory.WilsonVacuum.Limit.quartic_face
#print axioms Theory.WilsonVacuum.Limit.current
#print axioms Theory.WilsonVacuum.Limit.skew
#print axioms Theory.WilsonProbe.field_energy
#print axioms Theory.WilsonProbe.probe_energy
#print axioms Theory.WilsonVariance.density_square
#print axioms Theory.WilsonVariance.variance
#print axioms Theory.WilsonTent.data
#print axioms Theory.WilsonCritical.slow
#print axioms Theory.WilsonCritical.slow_state
#print axioms Theory.WilsonCritical.critical
#print axioms Theory.WilsonCritical.mass_vanishes
#print axioms Theory.WilsonCritical.special_slow
#print axioms Theory.WilsonCritical.special_critical
#print axioms finite_none
#print axioms no_uniform_gap
#print axioms energy_vanishes
