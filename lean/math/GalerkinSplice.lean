import math.GalerkinWindows

/-!
# Local uniqueness from the bounded evolution

A weak solution bounded on one closed interval can be continued
outside it by the unitary evolution. No conditions on the original
solution in the remote past or future enter the conclusion.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Topology Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → D → H} {ψ φ : ℝ → H} {a b M : ℝ}

def splice (a : ℝ) (ψ φ : ℝ → H) (t : ℝ) := if t ≤ a then ψ t else φ t

theorem Equation.splice_at (h : Equation B ψ) (g : Equation B φ) (e : ψ a = φ a) :
    Equation B (splice a ψ φ) := by
  have l (t : ℝ) (p : t ≤ a) : splice a ψ φ t = ψ t := ite_eq_left p
  have r (t : ℝ) (p : a ≤ t) : splice a ψ φ t = φ t := by
    rcases p.eq_or_lt with rfl|v
    · exact (l _ le_rfl).trans e
    exact ite_eq_right v.not_ge
  intro y t
  have left (p : t ≤ a) : HasDerivWithinAt (fun u => ⟪splice a ψ φ u,y.val⟫_ℂ)
      ⟪splice a ψ φ t,B t y⟫_ℂ (Iic a) t := by
    rw [l t p]
    exact (h y t).hasDerivWithinAt.congr_of_mem (fun u q => by rw [l u q]) p
  have right (p : a ≤ t) : HasDerivWithinAt (fun u => ⟪splice a ψ φ u,y.val⟫_ℂ)
      ⟪splice a ψ φ t,B t y⟫_ℂ (Ici a) t := by
    rw [r t p]
    exact (g y t).hasDerivWithinAt.congr_of_mem (fun u q => by rw [r u q]) p
  rcases lt_trichotomy t a with p|rfl|p
  · exact (left p.le).hasDerivAt (Iic_mem_nhds p)
  · exact ((left le_rfl).union (right le_rfl)).hasDerivAt (by simp)
  exact (right p.le).hasDerivAt (Ici_mem_nhds p)

variable (p : CompleteLaw B)
theorem CompleteLaw.interval (h : Equation B ψ) (u : a ≤ b)
    (v : ∀ t ∈ Icc a b, ‖ψ t‖ ≤ M) :
    ψ b = p.evolve a b (ψ a) := by
  let f := p.motion a (ψ a)
  let g := p.motion b (ψ b)
  have e : f a = ψ a := p.initial _ _
  have z : g b = ψ b := p.initial _ _
  let w := splice a f ψ
  have i : Equation B w := (p.solves _ _).splice_at h e
  have r : w b = ψ b := by
    rcases u.eq_or_lt with rfl|k
    · exact (ite_eq_left le_rfl).trans e
    exact ite_eq_right k.not_ge
  have k := i.splice_at (p.solves b (ψ b)) (r.trans z.symm)
  have d : Bounded (splice b w g) := by
    refine ⟨M,(norm_nonneg _).trans (v a ⟨le_rfl,u⟩),fun t => ?_⟩
    by_cases l : t ≤ b
    · rw [splice,ite_eq_left l]
      by_cases c : t ≤ a
      · change ‖splice a f ψ t‖ ≤ M
        rw [splice,ite_eq_left c]
        exact (p.short a (ψ a) t).trans (v _ ⟨le_rfl,u⟩)
      have eq : w t = ψ t := ite_eq_right c
      rw [eq]
      exact v _ ⟨(not_le.mp c).le,l⟩
    rw [splice,ite_eq_right l]
    exact (p.short b (ψ b) t).trans (v _ ⟨u,le_rfl⟩)
  have q := congrFun (p.identify a k d (x := ψ a) (by
    rw [splice,ite_eq_left u]; exact (ite_eq_left le_rfl).trans e)) b
  rw [splice,ite_eq_left le_rfl,r] at q
  exact q

theorem CompleteLaw.continuous_solution (h : Equation B ψ) (c : Continuous ψ)
    (a b : ℝ) : ψ b = p.evolve a b (ψ a) := by
  have f (s t : ℝ) (l : s ≤ t) : ψ t = p.evolve s t (ψ s) := by
    obtain ⟨C,k⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn c.continuousOn
    exact p.interval h l k
  rcases le_total a b with l|l
  · exact f _ _ l
  rw [f b a l,p.composable]
  exact (p.initial b (ψ b)).symm

end
end Theory.Galerkin
