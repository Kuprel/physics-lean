import math.GraphCore

/-!
# The deficiency test on a dense graph

The orthogonal residual of an adjoint vector after projection to the
closed graph lies in the adjoint with its quarter turn. The two
complex combinations are deficiency vectors at i and −i.
-/
namespace Theory.GraphDeficiency
noncomputable section
set_option autoImplicit false
open WithLp Complex Submodule Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Submodule ℂ (H × H)}

def NoDefect (G : Submodule ℂ (H × H)) :=
  ∀ c : ℂ, c = I ∨ c = -I → ∀ x, (x,c • x) ∈ G.adjoint → x = 0

theorem quarter {x y : H} (h : NoDefect G) (p : (x,y) ∈ G.adjoint)
    (q : (y,-x) ∈ G.adjoint) : x = 0 ∧ y = 0 := by
  have z (c : ℂ) (e : c = I ∨ c = -I) : x - c • y = 0 := by
    have f : c*c = -1 := by rcases e with rfl|rfl <;> simp
    apply h c e
    have g := G.adjoint.sub_mem p (G.adjoint.smul_mem c q)
    change (x - c • y, y - c • (-x)) ∈ G.adjoint at g
    rwa [smul_sub,smul_smul,f,neg_one_smul,sub_neg_eq_add,add_comm,
      ← sub_neg_eq_add y,← smul_neg]
  have a := z I (.inl rfl)
  have b := z (-I) (.inr rfl)
  rw [neg_smul,sub_neg_eq_add] at b
  have r : x = 0 := by
    apply smul_right_injective H (two_ne_zero (α := ℂ))
    change (2:ℂ) • x = (2:ℂ) • (0:H)
    rw [smul_zero,two_smul]
    exact (show x+x = x-I • y+(x+I • y) by abel).trans (by rw [a,b,add_zero])
  exact ⟨r,smul_right_injective H I_ne_zero
    (by change I • y = I • (0:H); rw [smul_zero,← sub_eq_zero.mp a,r])⟩

theorem adjoint_closure {K : Submodule ℂ (H × H)} (h : G ≤ K.adjoint) :
    G.topologicalClosure ≤ K.adjoint := by
  intro v hv
  rw [mem_adjoint_iff]
  intro a b hab
  have e : IsClosed {p : H × H | ⟪b,p.1⟫_ℂ - ⟪a,p.2⟫_ℂ = 0} :=
    isClosed_eq ((continuous_const.inner continuous_fst).sub
      (continuous_const.inner continuous_snd)) continuous_const
  exact closure_minimal (fun _ p => (mem_adjoint_iff _ _).mp (h p) a b hab) e hv

variable [CompleteSpace H]

theorem resolved (hs : G ≤ G.adjoint) (h : NoDefect G) :
    G.adjoint ≤ G.topologicalClosure := by
  let K := G.map (WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap
  have hmk : MapsTo (ofLp (p := 2)) (K : Set (WithLp 2 (H × H))) (G : Set (H × H)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp
  have : IsClosed (K.topologicalClosure : Set (WithLp 2 (H × H))) :=
    K.isClosed_topologicalClosure
  have : CompleteSpace K.topologicalClosure := IsClosed.completeSpace_coe
  intro p hp
  obtain ⟨u,hu,v,hv,e⟩ := K.topologicalClosure.exists_add_mem_mem_orthogonal (toLp 2 p)
  have hu' : u.ofLp ∈ G.topologicalClosure := hmk.closure (prod_continuous_ofLp 2 H H) hu
  have r : p = u.ofLp + v.ofLp := congrArg (ofLp (p := 2)) e
  have a : v.ofLp ∈ G.adjoint := by
    rw [r] at hp
    exact (G.adjoint.add_mem_iff_right (adjoint_closure hs hu')).mp hp
  have b : (v.ofLp.2,-v.ofLp.1) ∈ G.adjoint := by
    rw [mem_adjoint_iff]
    intro x y hxy
    have w := (mem_orthogonal _ _).mp hv (toLp 2 (x,y))
      (K.le_topologicalClosure ⟨(x,y),hxy,rfl⟩)
    simpa only [prod_inner_apply,ofLp_fst,ofLp_snd,inner_neg_right,sub_neg_eq_add,add_comm]
      using w
  have q := quarter h a b
  rw [r,show v.ofLp = 0 from Prod.ext q.1 q.2,add_zero]
  exact hu'

theorem essential (hd : Dense {x | ∃ y, (x,y) ∈ G}) (hs : G ≤ G.adjoint)
    (h : NoDefect G) : IsSelfAdjoint G.toLinearPMap.closure := by
  have ha : G.adjoint ≤ G.adjoint.adjoint := (resolved hs h).trans
    (adjoint_closure (by
      rintro ⟨x,y⟩ p
      rw [mem_adjoint_iff]
      intro a b hab
      have f := sub_eq_zero.mp ((mem_adjoint_iff _ _).mp hab x y p)
      change ⟪y,a⟫_ℂ = ⟪x,b⟫_ℂ at f
      apply sub_eq_zero.mpr
      change ⟪b,x⟫_ℂ = ⟪a,y⟫_ℂ
      rw [← inner_conj_symm,← inner_conj_symm a,f]))
  exact (DiracHamiltonian.essential hd hs ha).2.2.2

end
end Theory.GraphDeficiency
