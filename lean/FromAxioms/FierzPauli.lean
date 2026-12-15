import FromAxioms.VariationalResponse

/-!
# Reciprocity and the energy of a metric shear

Use the massless Fierz–Pauli action on a Fourier mode in signature
(−,+,+,+). Its four terms are written directly in terms of the field,
its divergence and its trace. The overall factor is fixed by coupling
to the metric source with coefficient one half and matching the
linearized Einstein equation K h = 2κ T.
-/
namespace FromAxioms.FierzPauli
noncomputable section
open Forces Reciprocity VariationalResponse GravitySign

abbrev Vec := Fin 4 → ℝ

def form (k : Vec) (u h : Field) :=
  ksq k * (pair u h - tr u * tr h) -
    2 * kdot (contract k u) (contract k h) + contract2 k u * tr h + tr u * contract2 k h

def free : Action := fun k h => form k h h / 2

theorem symmetric (k : Vec) (h u : Field) : form k u h = form k h u := by
  have hp : pair u h = pair h u :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hk (x y : Vec) : kdot x y = kdot y x :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [form, form, hp, hk (contract k u)]
  ring

theorem kernel (k : Vec) {u : Field} (hu : Sym u) (h : Field) :
    form k u h = pair u (candidate 1 (-1) 1 (-1) 1 k h) := by
  have div (v : Vec) :
      (∑ i, ∑ j, sgn i * sgn j * u i j * (k i * v j + k j * v i)) =
        2 * kdot (contract k u) v := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => sgn i * sgn j * u i j * (k i * v j))]
    simp only [kdot, contract, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hu i j]
    ring
  have diag (x : ℝ) : (∑ i, ∑ j, sgn i * sgn j * u i j * (eta i j * x)) = tr u * x := by
    rw [tr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · fin_cases i <;> simp [eta, sgn]
    · intro j _ hj
      simp [eta_of_ne (Ne.symm hj)]
    · simp
  rw [form, ← div, ← diag (contract2 k h)]
  rw [mul_sub, show ksq k * (tr u * tr h) = tr u * (ksq k * tr h) by ring, ← diag]
  rw [show contract2 k u = ∑ i, ∑ j, sgn i * sgn j * k i * k j * u i j from rfl]
  simp only [pair, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, candidate]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem variation : Generates free 1 (-1) 1 (-1) 1 := by
  intro k h u hh hu t
  have expand (x : ℝ) : free k (h + x • u) =
      free k h + x * form k u h + x^2 * form k u u / 2 := by
    have hw : Sym (h+x • u) := by
      intro i j
      simp only [Pi.add_apply, Pi.smul_apply, hh i j, hu i j]
    have linear (y z : Field) (hy : Sym y) :
        form k y (z + x • u) = form k y z + x * form k y u := by
      simp only [kernel k hy, pair, PremiseLinks.candidate_linear, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [free, linear _ _ hw, symmetric k h, symmetric k u (h + x • u),
      linear _ _ hh, linear _ _ hu, free, symmetric k u h]
    ring
  have h₁ : form k u (h + t • u) = form k u h + t * form k u u := by
    rw [kernel k hu, kernel k hu, kernel k hu]
    simp only [pair, PremiseLinks.candidate_linear, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [funext expand, ← kernel k hu, h₁]
  convert (((hasDerivAt_id' t).mul_const (form k u h)).const_add (free k h)).add
    ((((hasDerivAt_id' t).pow 2).mul_const (form k u u)).div_const 2) using 1 <;> first | rfl | ring

theorem reciprocal : Reciprocal 1 (-1) 1 (-1) 1 := reciprocity variation


/-- The sourced action in the convention δSₘ = δh·T/2. -/
def total (c : ℝ) (k : Vec) (T h : Field) := -(c * free k h) + pair h T / 2

theorem sourced (c : ℝ) (k : Vec) (T : Field) {h b : Field} (hh : Sym h) (hb : Sym b) :
    HasDerivAt (fun t : ℝ => total c k T (h+t • b))
      (-(c * pair b (candidate 1 (-1) 1 (-1) 1 k h)) + pair b T / 2) 0 := by
  have he (x : ℝ) : pair (h+x • b) T = pair h T + x * pair b T := by
    simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [total, he]
  simpa using! (((variation k h b hh hb 0).const_mul c).neg.add
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (pair b T)).const_add (pair h T)).div_const 2))

/-- Requiring the weak Einstein response fixes the kinetic normalization. -/
theorem normalization (κ c : ℝ) (hk : κ ≠ 0) :
    (∀ (k : Vec) (h b : Field), Sym h → Sym b →
      HasDerivAt (fun t : ℝ => total c k ((2*κ)⁻¹ • candidate 1 (-1) 1 (-1) 1 k h)
        (h+t • b)) 0 0) ↔ c = (4*κ)⁻¹ := by
  have rate (k : Vec) (h b : Field) (hh : Sym h) (hb : Sym b) :
      HasDerivAt (fun t : ℝ => total c k ((2*κ)⁻¹ • candidate 1 (-1) 1 (-1) 1 k h)
        (h+t • b)) (((4*κ)⁻¹ - c) * pair b (candidate 1 (-1) 1 (-1) 1 k h)) 0 := by
    have hs (T : Field) : pair b ((2*κ)⁻¹ • T) = (2*κ)⁻¹ * pair b T := by
      simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    convert sourced c k ((2*κ)⁻¹ • candidate 1 (-1) 1 (-1) 1 k h) hh hb using 1
    rw [hs]
    field_simp
    ring
  constructor
  · intro H
    have hs : Sym (shear 1) := by intro i j; simp [shear, and_comm, or_comm]
    have hx := (rate ![1,0,0,0] _ _ hs hs).unique (H _ _ _ hs hs)
    have hv := shear_value variation 1
    rw [lagrangian, normalized variation _ hs] at hv
    have hn : pair (shear 1) (candidate 1 (-1) 1 (-1) 1 ![1,0,0,0] (shear 1)) ≠ 0 := by
      linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hn)).symm
  · rintro rfl k h b hh hb
    simpa using rate k h b hh hb

theorem energy (κ v : ℝ) :
    let L := fun u => (4*κ)⁻¹ * lagrangian free u
    v * deriv L v - L v = v^2 / (4*κ) := by
  dsimp only
  rw [((shear_momentum variation v).const_mul (4*κ)⁻¹).deriv, shear_value variation]
  ring

end
end FromAxioms.FierzPauli
