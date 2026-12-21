import math.QuadraticDelay

/-!
# Combining two smooth pulse families

Superposition adds test generators. Two windows on opposite sides of
zero can therefore be solved by adding the two orbit segments with
their common endpoint subtracted.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies Galerkin Set
open CompactDrive (Covers covered)
open PacketFamily (Stationary Act)
open scoped InnerProductSpace Interval

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {t : ℂ} {x : I → H} {f : Prep I → K} {α : Act I}
  (m : Model t x f) (h : Stationary α x) (J L : Pulse I)

def Pulse.join : Pulse I where
  n := J.n+L.n
  legs := Fin.append J.legs L.legs
  profile := ⟨fun r => Fin.append (J.profile.val r) (L.profile.val r),by
    constructor
    · apply contDiff_pi.mpr
      intro i
      induction i using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact contDiff_pi.mp J.profile.property.1 j
      | right j =>
        simp only [Fin.append_right]
        exact contDiff_pi.mp L.profile.property.1 j
    obtain ⟨R,_,c⟩ := covered J.profile
    obtain ⟨S,_,d⟩ := covered L.profile
    apply HasCompactSupport.intro (isCompact_Icc (a := -(max R S)) (b := max R S))
    intro r a
    have u := le_of_not_ge (fun k => a (abs_le.mp k))
    rw [c r ((le_max_left _ _).trans u),d r ((le_max_right _ _).trans u)]
    funext i
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left]; rfl
    | right j => rw [Fin.append_right]; rfl⟩

def Pulse.term (s : ℝ) (t : ℂ) (f : Prep I → K) (p : Prep I) :=
  insertions ((J.path h).legs s) ((J.path h).amplitude s) t x f p

omit [CompleteSpace K] in
theorem Pulse.join_term (s : ℝ) (p : Prep I) :
    (J.join L).term h s t f p = J.term h s t f p + L.term h s t f p := by
  let v (z : Fin 2 → I) (a : ℂ) :=
    a • PairRemoval.create (α.change (-s) ∘ z) f p +
      starRingEnd ℂ a • PairRemoval.annihilate t x (α.change (-s) ∘ z) f p
  change (∑ i : Fin (J.n+L.n), v (Fin.append J.legs L.legs i)
    (Fin.append (J.profile.val s) (L.profile.val s) i)) =
      (∑ i, v (J.legs i) (J.profile.val s i)) + ∑ i, v (L.legs i) (L.profile.val s i)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

omit [CompleteSpace K] in
theorem Pulse.inactive {s : ℝ} (a : J.profile.val s = 0) (p : Prep I) :
    J.term h s t f p = 0 := by
  change insertions _ (J.profile.val s) _ _ _ _ = 0
  rw [a,dead]

theorem Model.late_start (q : ∀ r ≤ 0, L.profile.val r = 0) (y : K) {s : ℝ}
    (a : s ≤ 0) : m.propagator (L.path h) 0 s y = y := by
  apply m.still
  rw [uIcc_of_ge a]
  exact fun r e => L.inactive h (q r e.2)

theorem Model.early_finish (q : ∀ r ≥ 0, J.profile.val r = 0) (y : K) {s : ℝ}
    (a : 0 ≤ s) : m.propagator (J.path h) 0 s y = y := by
  apply m.still
  rw [uIcc_of_le a]
  exact fun r e => J.inactive h (q r e.1)

theorem Model.glue (a : ∀ r ≥ 0, J.profile.val r = 0) (b : ∀ r ≤ 0, L.profile.val r = 0)
    (y : K) (s : ℝ) :
    m.propagator ((J.join L).path h) 0 s y =
      m.propagator (J.path h) 0 s y + m.propagator (L.path h) 0 s y - y := by
  let v := fun s => m.propagator (J.path h) 0 s y
  let w := fun s => m.propagator (L.path h) 0 s y
  let ψ := fun s => v s + w s - y
  have q : Weak (m.test ((J.join L).path h)) ψ := by
    apply (m.weak_iff _).mpr
    intro p r
    have d : HasDerivAt (fun u => ⟪ψ u,f p⟫_ℂ)
        (Complex.I * ⟪v r,J.term h r t f p⟫_ℂ + Complex.I * ⟪w r,L.term h r t f p⟫_ℂ) r := by
      simp only [ψ,inner_sub_left,inner_add_left]
      exact ((m.trace (J.path h) 0 y p r).add (m.trace (L.path h) 0 y p r)).sub_const _
    change HasDerivAt _ (Complex.I * ⟪ψ r,(J.join L).term h r t f p⟫_ℂ) _
    rw [Pulse.join_term]
    apply d.congr_deriv
    rcases le_total 0 r with k|k
    · have o : v r = y := m.early_finish h J a y k
      simp only [J.inactive h (a r k),ψ,o,add_sub_cancel_left,zero_add,inner_zero_right,mul_zero]
    have o : w r = y := m.late_start h L b y k
    simp only [L.inactive h (b r k),ψ,o,add_sub_cancel_right,add_zero,inner_zero_right,mul_zero]
  have c : Bounded ψ := by
    have l : Bounded v := (m.system _).bounded _ _
    have k : Bounded w := (m.system _).bounded _ _
    have e : Bounded (fun _ : ℝ => y) := ⟨‖y‖,norm_nonneg _,fun _ => le_rfl⟩
    exact (l.add k).sub e
  have z : ψ 0 = y := by
    have p : v 0 = y := (m.system _).initial _ _
    have r : w 0 = y := (m.system _).initial _ _
    simp only [ψ,p,r,add_sub_cancel_right]
  exact (congrFun ((m.system _).identify 0 q c z) s).symm

end
end Theory.QuadraticWords
