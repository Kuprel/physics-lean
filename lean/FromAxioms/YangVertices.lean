import FromAxioms.YangAction

/-!
# Three- and four-point Yang–Mills vertices

Compute the mixed directional derivatives of the gauge-fixed density
on arbitrary jets. Directions need not be equal. The parameter r is the
coefficient of the square of the Lorenz gauge function.
-/
namespace FromAxioms.YangMills
noncomputable section
open FieldAction FieldEuler FieldNoether
open scoped ContDiff InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Algebra H) (m : Fin n → ℝ)
variable (r : ℝ)

def lorenz (z : J n H V) := ∑ i, m i • (z.2 i).1 i

def fixed (z : J n H V) := kinetic L m z + r * ⟪lorenz m z,lorenz m z⟫_ℝ

def δ (v : J n H V) (f : J n H V → ℝ) (z : J n H V) :=
  deriv (fun t : ℝ => f (z + t • v)) 0

def dF (z a : J n H V) (i j : Fin n) := linear L z a i j - linear L z a j i

def curl (a : J n H V) (i j : Fin n) := (a.2 i).1 j - (a.2 j).1 i

def B (a b : J n H V) (i j : Fin n) :=
  L.br (b.1.1 i) (a.1.1 j) - L.br (b.1.1 j) (a.1.1 i)

theorem dF_rate (z a b : J n H V) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => dF L (z+t•b) a i j) (B L a b i j) 0 := by
  have he (t : ℝ) : dF L (z+t•b) a i j = dF L z a i j + t • B L a b i j := by
    simp only [dF,B,linear,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,map_add,
      map_smul,add_apply,smul_apply,smul_sub]
    abel
  simp_rw [he]
  simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (B L a b i j)).const_add (dF L z a i j))

theorem lorenz_rate (z a : J n H V) :
    HasDerivAt (fun t : ℝ => lorenz m (z+t•a)) (lorenz m a) 0 := by
  have he (t : ℝ) : lorenz m (z+t•a) = lorenz m z + t • lorenz m a := by
    simp only [lorenz,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
      Prod.fst_add,Prod.smul_fst,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)
  simp_rw [he]
  simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (lorenz m a)).const_add (lorenz m z))

theorem derivative₁ (a : J n H V) :
    δ a (fixed L m r) = fun z =>
      (∑ i, ∑ j, (m i*m j / 2) * ⟪form L z i j,dF L z a i j⟫_ℝ) +
      2*r*⟪lorenz m z,lorenz m a⟫_ℝ := by
  funext z
  have hf (i j : Fin n) := form_rate L z a i j
  have hg := lorenz_rate m z a
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hf i j).inner ℝ (hf i j)).const_mul (m i*m j / 4)
  refine ((ht.add ((hg.inner ℝ hg).const_mul r)).deriv).trans ?_
  simp only [zero_smul,add_zero,dF]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (form L z i j) (_ - _)]
    ring
  · rw [real_inner_comm (lorenz m z) (lorenz m a)]
    ring


theorem derivative₂ (a b : J n H V) :
    δ b (δ a (fixed L m r)) = fun z =>
      (∑ i, ∑ j, (m i*m j / 2) * (⟪form L z i j,B L a b i j⟫_ℝ +
        ⟪dF L z b i j,dF L z a i j⟫_ℝ)) + 2*r*⟪lorenz m b,lorenz m a⟫_ℝ := by
  rw [derivative₁]
  funext z
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((form_rate L z b i j).inner ℝ (dF_rate L z a b i j)).const_mul (m i*m j / 2)
  have hg := ((lorenz_rate m z b).inner ℝ (hasDerivAt_const (0:ℝ) (lorenz m a))).const_mul (2*r)
  refine (ht.add hg).deriv.trans ?_
  simp only [dF,zero_smul,add_zero,inner_zero_right,zero_add]

theorem derivative₃ (a b c : J n H V) :
    δ c (δ b (δ a (fixed L m r))) = fun z =>
      ∑ i, ∑ j, (m i*m j / 2) * (⟪dF L z c i j,B L a b i j⟫_ℝ +
        (⟪dF L z b i j,B L a c i j⟫_ℝ + ⟪B L b c i j,dF L z a i j⟫_ℝ)) := by
  rw [derivative₂]
  funext z
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (((form_rate L z c i j).inner ℝ (hasDerivAt_const (0:ℝ) (B L a b i j))).add
        ((dF_rate L z b c i j).inner ℝ (dF_rate L z a c i j))).const_mul (m i*m j / 2)
  refine (ht.add_const (2*r*⟪lorenz m b,lorenz m a⟫_ℝ)).deriv.trans ?_
  simp only [dF,zero_smul,add_zero,inner_zero_right,zero_add]

/-- The three possible pairings of a curl with two gauge fields. -/
theorem cubic (a b c : J n H V) :
    δ c (δ b (δ a (fixed L m r))) 0 =
      ∑ i, ∑ j, (m i*m j / 2) * (⟪curl c i j,B L a b i j⟫_ℝ +
        (⟪curl b i j,B L a c i j⟫_ℝ + ⟪B L b c i j,curl a i j⟫_ℝ)) := by
  rw [derivative₃]
  simp [dF,linear,curl]

/-- The quartic contact vertex is independent of background and gauge parameter. -/
theorem quartic (a b c d z : J n H V) :
    δ d (δ c (δ b (δ a (fixed L m r)))) z =
      ∑ i, ∑ j, (m i*m j / 2) * (⟪B L c d i j,B L a b i j⟫_ℝ +
        (⟪B L b d i j,B L a c i j⟫_ℝ + ⟪B L b c i j,B L a d i j⟫_ℝ)) := by
  rw [derivative₃]
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (((dF_rate L z c d i j).inner ℝ (hasDerivAt_const (0:ℝ) (B L a b i j))).add
        (((dF_rate L z b d i j).inner ℝ (hasDerivAt_const (0:ℝ) (B L a c i j))).add
          ((hasDerivAt_const (0:ℝ) (B L b c i j)).inner ℝ (dF_rate L z a d i j)))).const_mul
            (m i*m j / 2)
  refine ht.deriv.trans ?_
  simp only [inner_zero_right,inner_zero_left,add_zero,zero_add]


end
end FromAxioms.YangMills

/-! ## The Faddeev–Popov operator in Lorenz gauge -/
namespace FromAxioms.YangMills
noncomputable section
open FieldAction FieldEuler FieldNoether
open scoped ContDiff InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Algebra H) (m : Fin n → ℝ)
variable {u : X n → Fields n H V} {ξ : X n → H}

/-- Use the sign convention M = −∂ᵢDⁱ. -/
def ghost (A : Fin n → X n → H) (ξ : X n → H) (x : X n) :=
  - ∑ i, m i • shift (D L A i ξ) i x

theorem ghost_derivative (hu : ContDiff ℝ ∞ u) (hξ : ContDiff ℝ ∞ ξ) (x : X n) :
    HasDerivAt (fun t : ℝ => lorenz m (jet u x + t • jet (gauge L u ξ) x))
      (- ghost L m (connection u) ξ x) 0 := by
  apply (lorenz_rate m _ _).congr_deriv
  rw [ghost,neg_neg,lorenz]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ((project (H := H) (V := V) i).hasFDerivAt.comp x
    ((gauge_smooth L hu hξ).differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun f => m i • f (axis i)) h.symm

theorem ghost_expansion {A : Fin n → X n → H} (h : Smooth A) (hξ : ContDiff ℝ ∞ ξ) (x : X n) :
    ghost L m A ξ x = - ∑ i, m i • (shift (shift ξ i) i x +
      (L.br (A i x) (shift ξ i x) + L.br (shift (A i) i x) (ξ x))) := by
  unfold ghost D
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [diff_add (shift_smooth hξ i) ((L.br.contDiff.comp (h i)).clm_apply hξ),
    bracket_rule L (h i) hξ]


end
end FromAxioms.YangMills
