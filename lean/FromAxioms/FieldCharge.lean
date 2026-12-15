import FromAxioms.FieldNoether

/-!
# Charge, spatial flux and surface terms

Integrate the local identity over a compact spacetime box, with coordinate
zero as time. The time faces give the initial and final charges. All spatial
faces contribute to the balance, even for a stationary field. A spatial
divergence added to a density changes the charge by its surface integral.
-/
namespace FromAxioms.FieldCharge

open FieldAction FieldEuler FieldNoether MeasureTheory Set
open scoped ContDiff
noncomputable section

variable {n : ℕ} (J : Current (n+1)) (a b : X (n+1))

def face (i : Fin (n+1)) (s : ℝ) : ℝ :=
  ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), J i (i.insertNth s y)

def net (i : Fin (n+1)) := face J a b i (b i) - face J a b i (a i)
def charge (t : ℝ) := face J a b 0 t
def outward := ∑ i : Fin n, net J a b i.succ

theorem continuous_div {m : ℕ} {K : Current m} (h : ∀ i, ContDiff ℝ ∞ (K i)) :
    Continuous (div K) :=
  continuous_finsetSum _ fun i _ => ((h i).continuous_fderiv (by simp)).clm_apply continuous_const

theorem faces (hle : a ≤ b) (h : ∀ i, ContDiff ℝ ∞ (J i)) :
    (∫ x in Icc a b, div J x) = ∑ i, net J a b i :=
  integral_divergence_of_hasFDerivAt_off_countable' a b hle J (fun i => fderiv ℝ (J i))
    ∅ countable_empty (fun i => (h i).continuous.continuousOn)
    (fun x _ i => ((h i).differentiable (by simp) x).hasFDerivAt)
    ((continuous_div h).continuousOn.integrableOn_compact isCompact_Icc)

theorem balance (hle : a ≤ b) (h : ∀ i, ContDiff ℝ ∞ (J i)) :
    charge J a b (b 0) - charge J a b (a 0) + outward J a b =
      ∫ x in Icc a b, div J x := by
  rw [faces J a b hle h, Fin.sum_univ_succ]
  rfl

def Balanced : Prop :=
  charge J a b (b 0) = charge J a b (a 0) - outward J a b

theorem of_conserved (hle : a ≤ b) (h : ∀ i, ContDiff ℝ ∞ (J i)) (z : ∀ x, div J x = 0) :
    Balanced J a b := by
  have e := balance J a b hle h
  simp only [z, integral_zero] at e
  unfold Balanced
  linarith

theorem isolated (h : Balanced J a b)
    (side : ∀ i : Fin n, face J a b i.succ (b i.succ) = face J a b i.succ (a i.succ)) :
    charge J a b (b 0) = charge J a b (a 0) := by
  unfold Balanced outward at h
  simpa only [net, side, sub_self, Finset.sum_const_zero, sub_zero] using h

/-- The same theorem on a spatial box quantifies the improvement term
of a charge density. Its contribution is supported on the boundary. -/
theorem improvement (hle : a ≤ b) (h : ∀ i, ContDiff ℝ ∞ (J i))
    {ρ : X (n+1) → ℝ} (c : Continuous ρ) :
    (∫ x in Icc a b, ρ x + div J x) - (∫ x in Icc a b, ρ x) = ∑ i, net J a b i := by
  rw [integral_add (c.continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_div h).continuousOn.integrableOn_compact isCompact_Icc), add_sub_cancel_left, faces J a b hle h]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Jet (n+1) V → ℝ} {u w : X (n+1) → V}
  (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)

include hL hu in
/-- With a general variation the integrated boundary term need not vanish. -/
theorem variation_faces (hle : a ≤ b) (hw : ContDiff ℝ ∞ w) :
    (∫ x in Icc a b, variation L u w x) =
      (∫ x in Icc a b, euler L u x (w x)) + ∑ i, net (boundary L u w) a b i := by
  have c := (euler_continuous hL hu).clm_apply hw.continuous
  have h := boundary_smooth hL hu hw
  simp_rw [local_identity hL hu hw]
  rw [integral_add (c.continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_div h).continuousOn.integrableOn_compact isCompact_Icc), faces _ a b hle h]

include hL hu in
theorem translations (hle : a ≤ b) (s : Stationary L u) (j : Fin (n+1)) :
    Balanced (stress L u j) a b := by
  apply of_conserved _ a b hle (stress_smooth hL hu j)
  intro x
  rw [stress_identity hL hu, (stationary_iff hL hu).mp s, zero_apply, neg_zero]

include hL hu in
theorem rotations (hle : a ≤ b) (s : Stationary L u) {A : V →L[ℝ] V}
    (S : Symmetry L A) : Balanced (internal L u A) a b :=
  of_conserved _ a b hle (internal_smooth hL hu _) (conserved hL hu s S).2

end
end FromAxioms.FieldCharge
