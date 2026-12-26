import checks.CheckGapStressEnergy
import checks.CheckBoostFrame

/-!
# Time translations from the continued stress of the selected theory

The smearing comes from a real time test of integral one and a
compact spatial cutoff. Both are kept finite.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open WilsonTime
open scoped Matrix.Norms.Frobenius
variable {d R : ℝ} {f : 𝓢(ℝ,ℂ)} {c : 𝓢(Space,ℂ)} {q : YangMills.TestFunction}

theorem continued (P : Phases T) : ContinuedStress T T.theory := by
  let F := fun s : Σ H : HilbertSpace, WightmanTheory H T.labels =>
    ContinuedStress T s.2
  have h : F (P.phaseTheory T.selected) := P.continuedStress _
  rw [P.selectedTheory] at h
  exact h

def dt (m : YangMills.TestFunction) : YangMills.TestFunction :=
  -SchwartzMap.evalCLM ℝ Spacetime ℂ (along 1) (SchwartzMap.fderivCLM ℝ Spacetime ℂ m)

theorem dt_apply (m : YangMills.TestFunction) (x : Spacetime) :
    dt m x = -Maxwell.partialD timeAxis m x := rfl

def implements (T : Hierarchy C) (d : ℝ) (Q : Op T) : Prop :=
  ∀ (a : T.labels.carrier) (m : YangMills.TestFunction), tsupport m ⊆ region d →
    Complex.I • (Q * T.theory.fields.field a m - T.theory.fields.field a m * Q) =
      T.theory.fields.field a (dt m)

structure Smearing (d : ℝ) (f : 𝓢(ℝ,ℂ)) (c : 𝓢(Space,ℂ)) (q : YangMills.TestFunction) : Prop where
  timeCompact : HasCompactSupport ⇑f
  realValued : ∀ t, ((f t).re : ℂ) = f t
  mass : (∫ t, f t) = 1
  spaceCompact : HasCompactSupport ⇑c
  agrees : ∀ x, q x = c (spatial x) * f (time x)
  distance : ∃ X : Set Spacetime, IsCompact X ∧ region d ⊆ X ∧
    ∃ o : Space, ∃ r : ℝ, 0 < r ∧ EqOn ⇑c (fun _ => 1) (Metric.ball o r) ∧
      ∀ x : Spacetime, time x ∈ tsupport f → spatial x ∉ Metric.ball o r →
        ∀ z ∈ X, x-z ∈ spacelike

theorem velocity (x : Spacetime) (a : Axis) :
    affineVelocity (along 1) 0 x a = if a = timeAxis then 1 else 0 := by
  simp [affineVelocity,along,timeAxis]

theorem collapse_charge (T : Hierarchy C) (u : Smearing d f c q)
    {J : Axis → YangMills.TestFunction}
    (j : ∀ a x, J a x = (affineVelocity (along 1) 0 x a : ℂ) * (c (spatial x) * f (time x))) :
    (∑ b, T.theory.fields.field (minkowskiStress T timeAxis b) (J b)) =
      T.theory.fields.field (density T) q := by
  rw [Finset.sum_eq_single timeAxis]
  · have e : J timeAxis = q := by
      apply SchwartzMap.ext
      intro x
      simp only [j,velocity,ite_true,Complex.ofReal_one,one_mul,u.agrees]
    rw [e]
    rfl
  · intro b _ hb
    have e : J b = 0 := by
      apply SchwartzMap.ext
      intro x
      simp [j,velocity,hb]
    rw [e,map_zero]
  simp

theorem collapse_derivative (a : T.labels.carrier) (m : YangMills.TestFunction)
    {D : Axis → YangMills.TestFunction}
    (j : ∀ b x, D b x = -Maxwell.partialD b
      (fun y => (affineVelocity (along 1) 0 y b : ℂ) * m y) x) :
    (∑ b, T.theory.fields.field a (D b)) = T.theory.fields.field a (dt m) := by
  rw [Finset.sum_eq_single timeAxis]
  · have e : D timeAxis = dt m := by
      apply SchwartzMap.ext
      intro x
      simp only [j,velocity,ite_true,Complex.ofReal_one,one_mul,dt_apply]
    rw [e]
  · intro b _ hb
    have e : D b = 0 := by
      apply SchwartzMap.ext
      intro x
      simp [j,velocity,hb,Maxwell.partialD]
    rw [e,map_zero]
  simp

theorem generator (h : T.Reconstructed) (P : Phases T) (u : Smearing d f c q) :
    implements T d (T.theory.fields.field (density T) q) := by
  intro a m hm
  obtain ⟨⟨n,B⟩,rfl⟩ := h.covers a
  let γ : ℝ → ProperLorentz := fun _ => Motion.lorentz 0
  have e : (γ 0).val = 1 := Units.ext BoostAxis.B_zero
  have v : HasDerivAt (fun t => lorentzMatrix (γ t)) 0 0 :=
    hasDerivAt_const (0:ℝ) (lorentzMatrix (Motion.lorentz 0))
  obtain ⟨W,Y,j,k,b⟩ := (continued P).implements n B γ e 0 v (along 1)
  have i : W = fun _ => B := by
    funext t
    apply h.injective n
    rw [j]
    change T.theory.poincare.onLabels (Motion.move T 0) _ = _
    rw [Motion.move_zero,h.axioms.w2.labelIdentity]
  have y : Y = 0 := k.unique (i.symm ▸ hasDerivAt_const (0:ℝ) B)
  obtain ⟨X,l,s,r⟩ := u.distance
  obtain ⟨J,D,g₁,g₂,g₃⟩ :=
    b X l f u.timeCompact u.realValued u.mass c u.spaceCompact r m (hm.trans s)
  dsimp only at g₃
  rw [collapse_charge T u g₁,collapse_derivative _ _ g₂,y,map_zero,map_zero,
    LinearMap.zero_apply,zero_add] at g₃
  exact g₃

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.continued
#print axioms WilsonPublicCheck.Charge.dt
#print axioms WilsonPublicCheck.Charge.dt_apply
#print axioms WilsonPublicCheck.Charge.implements
#print axioms WilsonPublicCheck.Charge.Smearing
#print axioms WilsonPublicCheck.Charge.velocity
#print axioms WilsonPublicCheck.Charge.collapse_charge
#print axioms WilsonPublicCheck.Charge.collapse_derivative
#print axioms WilsonPublicCheck.Charge.generator
