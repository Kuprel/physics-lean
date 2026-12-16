import FromAxioms.FieldCharge

/-!
# Curvature and the Yang–Mills differential identities

Work in a trivialisation, using the Lie algebra of the compact group
and a positive invariant inner product. All identities are local and the
connection coefficients are arbitrary smooth functions.
-/

namespace FromAxioms.YangMills
noncomputable section
open FieldAction FieldEuler FieldNoether
open scoped ContDiff InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The algebraic data used from a compact gauge group. -/
structure Algebra (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  br : H →L[ℝ] H →L[ℝ] H
  skew : ∀ x y, br x y = -br y x
  jacobi : ∀ x y z, br x (br y z) - br y (br x z) = br (br x y) z
  invariant : ∀ x y z, ⟪br x y,z⟫_ℝ + ⟪y,br x z⟫_ℝ = 0

variable (L : Algebra H) {A : Fin n → X n → H} {u v : X n → H}

def D (A : Fin n → X n → H) (i : Fin n) (u : X n → H) (x : X n) :=
  shift u i x + L.br (A i x) (u x)

def F (A : Fin n → X n → H) (i j : Fin n) (x : X n) :=
  shift (A j) i x - shift (A i) j x + L.br (A i x) (A j x)

def Smooth (A : Fin n → X n → H) := ∀ i, ContDiff ℝ ∞ (A i)

theorem alt (i j : Fin n) : F L A i j = - F L A j i := by
  funext x
  simp only [F,Pi.neg_apply]
  rw [L.skew]
  abel

theorem D_smooth (h : Smooth A) (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (D L A i u) :=
  (shift_smooth hu i).add ((L.br.contDiff.comp (h i)).clm_apply hu)

theorem F_smooth (h : Smooth A) (i j : Fin n) : ContDiff ℝ ∞ (F L A i j) :=
  ((shift_smooth (h j) i).sub (shift_smooth (h i) j)).add
    ((L.br.contDiff.comp (h i)).clm_apply (h j))

theorem bracket_rule (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin n) (x : X n) :
    shift (fun y => L.br (u y) (v y)) i x =
      L.br (u x) (shift v i x) + L.br (shift u i x) (v x) := by
  have h := (L.br.hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).clm_apply
    (hv.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun f => f (axis i)) h.fderiv

theorem mixed (hu : ContDiff ℝ ∞ u) (i j : Fin n) (x : X n) :
    shift (shift u j) i x = shift (shift u i) j x := by
  have e := commute hu i x
  have h := (hu.differentiable (by simp) x).hasFDerivAt.prodMk
    (hasFDerivAt_pi.mpr fun k => ((shift_smooth hu k).differentiable (by simp) x).hasFDerivAt)
  change HasFDerivAt (jet u) _ x at h
  rw [h.fderiv] at e
  exact congrArg (fun p => p.2 j) e

theorem diff_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin n) (x : X n) :
    shift (fun y => u y + v y) i x = shift u i x + shift v i x := by
  exact congrArg (fun f => f (axis i))
    (((hu.differentiable (by simp) x).hasFDerivAt.add
      (hv.differentiable (by simp) x).hasFDerivAt).fderiv)

theorem diff_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin n) (x : X n) :
    shift (fun y => u y - v y) i x = shift u i x - shift v i x := by
  exact congrArg (fun f => f (axis i))
    (((hu.differentiable (by simp) x).hasFDerivAt.sub
      (hv.differentiable (by simp) x).hasFDerivAt).fderiv)


theorem DD (h : Smooth A) (hu : ContDiff ℝ ∞ u) (i j : Fin n) (x : X n) :
    D L A i (D L A j u) x = shift (shift u j) i x +
      (L.br (A j x) (shift u i x) + L.br (shift (A j) i x) (u x)) +
      (L.br (A i x) (shift u j x) + L.br (A i x) (L.br (A j x) (u x))) := by
  unfold D
  erw [diff_add (shift_smooth hu j) ((L.br.contDiff.comp (h j)).clm_apply hu),
    bracket_rule L (h j) hu,map_add]

/-- The curvature is the commutator of covariant derivatives in
the adjoint representation. -/
theorem curvature (h : Smooth A) (hu : ContDiff ℝ ∞ u) (i j : Fin n) (x : X n) :
    D L A i (D L A j u) x - D L A j (D L A i u) x = L.br (F L A i j x) (u x) := by
  rw [DD L h hu,DD L h hu,mixed hu i j,F,map_add,map_sub,
    add_apply,sub_apply,← L.jacobi]
  abel

theorem DF (h : Smooth A) (i j k : Fin n) (x : X n) :
    D L A i (F L A j k) x =
      (shift (shift (A k) j) i x - shift (shift (A j) k) i x) +
      (L.br (A j x) (shift (A k) i x) - L.br (A k x) (shift (A j) i x)) +
      ((L.br (A i x) (shift (A k) j x) - L.br (A i x) (shift (A j) k x)) +
        L.br (A i x) (L.br (A j x) (A k x))) := by
  unfold D F
  erw [diff_add ((shift_smooth (h k) j).sub (shift_smooth (h j) k))
    ((L.br.contDiff.comp (h j)).clm_apply (h k)),
    diff_sub (shift_smooth (h k) j) (shift_smooth (h j) k),
    bracket_rule L (h j) (h k),L.skew (shift (A j) i x),map_add,map_sub,sub_eq_add_neg]
  abel

theorem bianchi (h : Smooth A) (i j k : Fin n) (x : X n) :
    D L A i (F L A j k) x + D L A j (F L A k i) x + D L A k (F L A i j) x = 0 := by
  rw [DF L h,DF L h,DF L h,mixed (h k) i j,mixed (h j) i k,mixed (h i) j k,
    L.skew (A k x) (A i x),map_neg,L.skew (A k x) (L.br _ _),← L.jacobi]
  abel


end
end FromAxioms.YangMills

/-! ## Raising both curvature indices with a constant diagonal metric -/

namespace FromAxioms.YangMills
noncomputable section
open FieldAction FieldEuler FieldNoether
open scoped ContDiff InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (L : Algebra H) {A : Fin n → X n → H} {u v : X n → H}
variable (m : Fin n → ℝ)

def P (A : Fin n → X n → H) (i j : Fin n) : X n → H := (m i * m j) • F L A i j

theorem P_alt (i j : Fin n) : P L m A i j = - P L m A j i := by
  rw [P,P,alt L i j,mul_comm,smul_neg]

theorem P_smooth (h : Smooth A) (i j : Fin n) : ContDiff ℝ ∞ (P L m A i j) :=
  contDiff_const.smul (F_smooth L h i j)

theorem D_neg (i : Fin n) : D L A i (-u) = -D L A i u := by
  funext x
  simp [D,shift,fderiv_neg,add_comm]

theorem D_sum {f : Fin n → X n → H} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (i : Fin n) (x : X n) :
    D L A i (fun y => ∑ j, f j y) x = ∑ j, D L A i (f j) x := by
  have hh := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => ((hf j).differentiable (by simp) x).hasFDerivAt)
  simp only [D,shift,hh.fderiv,map_sum,sum_apply,Finset.sum_add_distrib]

def divergence (A : Fin n → X n → H) (j : Fin n) (x : X n) :=
  ∑ i, D L A i (P L m A i j) x

def Equation (A J : Fin n → X n → H) := ∀ j x, divergence L m A j x = J j x

theorem cancel_neg {a : H} (h : -a = a) : a = 0 := by
  have h₂ : (2:ℝ) • a = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero];exact h
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

theorem self_br (a : H) : L.br a a = 0 := cancel_neg (L.skew a a).symm

theorem interchange (h : Smooth A) (i j : Fin n) (x : X n) :
    D L A j (D L A i (P L m A i j)) x = -D L A i (D L A j (P L m A j i)) x := by
  have he := curvature L h (P_smooth L m h i j) j i x
  have hz : L.br (F L A j i x) (P L m A i j x) = 0 := by
    rw [P,alt L j i,Pi.neg_apply,Pi.smul_apply,map_neg,neg_apply,map_smul,self_br,smul_zero,neg_zero]
  rw [hz,sub_eq_zero] at he
  rw [he,P_alt L m j i,D_neg,D_neg,Pi.neg_apply,neg_neg]

/-- The source in the Yang–Mills equation has zero covariant divergence.
The two derivatives do not commute in general. Their commutator here
vanishes because its two colour arguments are proportional. -/
theorem conserved {J : Fin n → X n → H} (h : Smooth A) (eq : Equation L m A J) (x : X n) :
    ∑ j, D L A j (J j) x = 0 := by
  have hj (j : Fin n) : J j = fun y => ∑ i, D L A i (P L m A i j) y :=
    funext fun y => (eq j y).symm
  simp_rw [hj,D_sum L (fun i => D_smooth L h (P_smooth L m h i _) i)]
  apply cancel_neg
  conv_lhs => arg 1; rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (interchange L m h j i x).symm


end
end FromAxioms.YangMills
