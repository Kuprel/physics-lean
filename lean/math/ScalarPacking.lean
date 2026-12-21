import math.SingletLimit

/-!
# Replacing the leading layer by independent scalar packets

When both legs coincide, the ordinary boson layer has a second
realization using any one-particle scalar modes with squared kernel.
The other layers stay orthogonal in every mixed degree, so they can
be put in a second summand without changing a single inner product.
-/
namespace Theory.ScalarPacking
noncomputable section
set_option autoImplicit false
open BosonPermanent SingletClusters SingletMinor SingletLeading ColourPolynomial
open scoped InnerProductSpace ComplexConjugate

variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D k l : ℕ}

theorem separate (x : Slots k → H) (y : Slots l → H) (a : k ≠ l) (r s : ℕ) :
    ⟪layer x r, layer y s⟫_ℂ = 0 := by
  by_cases e : r = s
  · subst s
    have z : IsEmpty (Slots k ≃ Slots l) := by
      constructor
      intro u
      have c := Fintype.card_congr u
      simp only [Slots,Legs,Fintype.card_prod,Fintype.card_fin] at c
      omega
    rw [layer_inner]
    simp [ColourSupport.ontoSum,term,contractions]
  exact SingletClusters.orthogonal x y e

theorem mixed (D : ℕ) (x : Slots k → H) (y : Slots l → H) :
    ⟪correction D x,leading y⟫_ℂ = 0 := by
  by_cases a : k = l
  · subst l
    exact SingletLeading.orthogonal D x y
  have e : (Real.sqrt (l.factorial:ℝ) : ℂ) ≠ 0 := by
    have := Nat.factorial_pos l
    exact_mod_cast (show Real.sqrt (l.factorial:ℝ) ≠ 0 by positivity)
  apply mul_left_cancel₀ e
  rw [mul_zero,← inner_smul_right,← top,correction,sum_inner]
  simp only [inner_smul_left,separate x y a,mul_zero,Finset.sum_const_zero]

def root (D k : ℕ) := (Real.sqrt (avoid k (D:ℝ)⁻¹) : ℂ)

theorem split_inner (d : 0 < D) (x : Slots k → H) (y : Slots l → H) :
    ⟪scaled D x,scaled D y⟫_ℂ =
      ⟪root D k • leading x,root D l • leading y⟫_ℂ + ⟪correction D x,correction D y⟫_ℂ := by
  have e := inner_eq_zero_symm.mp (mixed D y x)
  simp only [SingletLeading.split d,root,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,mixed D x y,e,mul_zero,add_zero,zero_add]
  exact add_comm _ _

def twice (x : I → H) (p : Fin k → I) (a : Slots k) := x (p a.1)

variable {x : I → H} {u : I → K}

omit [CompleteSpace K] in
theorem cluster_pair (b : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪x i,x j⟫_ℂ^2) (p q : Fin k → I)
    (i j : Fin k) :
    ⟪particle (twice x p) i,particle (twice x q) j⟫_ℂ =
      2 * ⟪u (p i), u (q j)⟫_ℂ := by
  rw [b]
  simpa [particle,twice,Nat.factorial] using repeated 2 (x (p i)) (x (q j))

theorem scalar (b : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪x i,x j⟫_ℂ^2)
    (p : Fin k → I) (q : Fin l → I) :
    ⟪weight 2 ^ k • leading (twice x p), weight 2 ^ l • leading (twice x q)⟫_ℂ =
      ⟪sym (u ∘ p),sym (u ∘ q)⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,leading,leading]
  by_cases e : k = l
  · subst l
    rw [sym_inner,sym_inner,permanent,permanent,← mul_assoc,map_pow,← mul_pow,weight_sq]
    simp only [cluster_pair b,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,Function.comp_apply,← Finset.mul_sum]
    push_cast
    rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ (by norm_num),one_pow,one_mul]
  rw [BosonPermanent.orthogonal _ _ e,BosonPermanent.orthogonal _ _ e,mul_zero,mul_zero]

def bulk (D : ℕ) (u : I → K) (x : I → H) (p : Fin k → I) :
    WithLp 2 (Fock K × Fock (Fock H)) :=
  WithLp.toLp 2 (root D k • sym (u ∘ p),weight 2 ^ k • correction D (twice x p))

theorem bulk_inner (d : 0 < D) (b : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪x i,x j⟫_ℂ^2)
    (p : Fin k → I) (q : Fin l → I) :
    ⟪bulk D u x p,bulk D u x q⟫_ℂ =
      ⟪weight 2 ^ k • scaled D (twice x p),weight 2 ^ l • scaled D (twice x q)⟫_ℂ := by
  simp only [bulk,WithLp.prod_inner_apply,inner_smul_left,inner_smul_right,split_inner d]
  rw [← scalar b p q]
  simp only [inner_smul_left,inner_smul_right]
  ring

end
end Theory.ScalarPacking
