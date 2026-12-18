import math.OpticalSymbol

/-!
# Eliminating the first field correction without choosing a potential
-/
namespace Theory.FieldOptics
noncomputable section
open Matrix Curvature Maxwell OpticalPhase MaxwellOptics
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
  (δ : Fin n → Derivation ℝ A A) (Γ : Fin n → Matrix (Fin n) (Fin n) A)
  (g q : Matrix (Fin n) (Fin n) A)

def exterior (F : Form n A) (i j l : Fin n) :=
  δ i (F j l) + δ j (F l i) + δ l (F i j)

/-- Coefficients of the next order of both vacuum equations. In the
real expansion the cosine and sine quadratures are interchanged here. -/
structure Next (k : Fin n → A) (F H : Form n A) : Prop where
  skew : Hᵀ = -H
  bianchi : ∀ i j l, exterior δ F i j l + exteriorSymbol k H i j l = 0
  source : ∀ d, current δ Γ q F d + contract q k H d = 0

variable {k a b : Fin n → A} {F H : Form n A} {r : Fin n}

theorem exterior_wedge (hd : Commuting δ) (S : A) (a : Fin n → A) (i j l) :
    exterior δ (wedge (grad δ S) a) i j l =
    -exteriorSymbol (grad δ S) (fieldStrength δ a) i j l := by
  simp only [exterior,exteriorSymbol,wedge_apply,grad,fieldStrength_apply,
    map_sub,Derivation.leibniz,smul_eq_mul]
  rw [hd i j S,hd i l S,hd j l S]
  ring

theorem correction (hd : Commuting δ) (S : A) (hr : IsUnit (grad δ S r))
    (h : Next δ Γ q (grad δ S) (wedge (grad δ S) a) H) :
    ∃ b, H = fieldStrength δ a + wedge (grad δ S) b := by
  have sk : (H - fieldStrength δ a)ᵀ = -(H - fieldStrength δ a) := by
    rw [transpose_sub,h.skew,fieldStrength_antisymm]
    abel
  have e (i j l) : exteriorSymbol (grad δ S) (H - fieldStrength δ a) i j l = 0 := by
    have p := h.bianchi i j l
    rw [exterior_wedge δ hd] at p
    simp only [exteriorSymbol,Matrix.sub_apply] at p ⊢
    linear_combination p
  obtain ⟨b,hb⟩ := factor hr sk e
  exact ⟨b,by rw [← hb]; abel⟩

omit [Algebra ℝ A] in
theorem contract_add (k : Fin n → A) (F H : Form n A) d :
    contract q k (F+H) d = contract q k F d + contract q k H d := by
  simp only [contract,pair,Matrix.add_apply,mul_add,Finset.sum_add_distrib]

theorem contract_d (ht : TorsionFree Γ) (k a : Fin n → A) d :
    contract q k (fieldStrength δ a) d =
    along δ Γ q k a d - pair q k (nablaCo δ Γ d a) := by
  simp only [contract,pair,along,fieldStrength_eq_covariant δ Γ ht,mul_sub,
    Finset.sum_sub_distrib]

theorem current_wedge (k a : Fin n → A) d :
    current δ Γ q (wedge k a) d =
      covDiv δ Γ q k * a d + along δ Γ q k a d -
      (covDiv δ Γ q a * k d + along δ Γ q a k d) := by
  rw [current,wedge,divergence_sub,div_product,div_product]

theorem cross_terms (hd : Commuting δ) (ht : TorsionFree Γ)
    (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (S : A) (ha : pair q (grad δ S) a = 0) d :
    along δ Γ q a (grad δ S) d + pair q (grad δ S) (nablaCo δ Γ d a) = 0 := by
  have e := derivative δ Γ g q hg hi hc d (grad δ S) a
  rw [ha,map_zero,swap q (inverse_symm g q hg hi) _ a] at e
  rw [along,show (fun j => nablaCo δ Γ j (grad δ S) d) = nablaCo δ Γ d (grad δ S) from
    funext fun j => hessian δ Γ hd ht S j d]
  exact e.symm

/-- Gauge-independent transport, valid for every representative of a
given nonzero leading field. -/
theorem transport_mod (hd : Commuting δ) (ht : TorsionFree Γ)
    (hg : gᵀ = g) (hi : g * q = 1) (hc : Compatible δ Γ g)
    (S : A) (hr : IsUnit (grad δ S r)) (hf : RegularWave F)
    (h : Principal q (grad δ S) F) (l : Next δ Γ q (grad δ S) F H)
    (e : F = wedge (grad δ S) a) :
    ∃ z : A, ∀ d, transport δ Γ q (grad δ S) a d = z * grad δ S d := by
  have hk := characteristic q h hf e
  have ha := transverse q h hf hr e
  subst F
  obtain ⟨b,hb⟩ := correction δ Γ q hd S hr l
  refine ⟨covDiv δ Γ q a + pair q (grad δ S) b,fun d => ?_⟩
  have t := l.source d
  rw [hb,current_wedge,contract_add,contract_d δ Γ q ht,contract_wedge,hk] at t
  rw [transport]
  linear_combination t + cross_terms δ Γ g q hd ht hg hi hc S ha d


end
end Theory.FieldOptics
