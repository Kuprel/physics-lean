import FromAxioms.YangMills

/-!
# First variation of the Yang–Mills kinetic term

The multiplet consists of a connection and an arbitrary matter field.
Differentiate on the full first jet and only then insert test directions.
-/
namespace FromAxioms.YangMills
noncomputable section
open FieldAction FieldEuler FieldNoether
open scoped ContDiff InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Algebra H) (m : Fin n → ℝ)

abbrev Fields (n : ℕ) (H V : Type*) := (Fin n → H) × V
abbrev J (n : ℕ) (H V : Type*) := Jet n (Fields n H V)

def form (z : J n H V) (i j : Fin n) :=
  ((z.2 i).1 j) - ((z.2 j).1 i) + L.br (z.1.1 i) (z.1.1 j)

def linear (z v : J n H V) (i j : Fin n) :=
  ((v.2 i).1 j) + L.br (z.1.1 i) (v.1.1 j)

def raised (z : J n H V) (i j : Fin n) := (m i * m j) • form L z i j

def kinetic (z : J n H V) :=
  ∑ i, ∑ j, (m i*m j / 4) * ⟪form L z i j,form L z i j⟫_ℝ

theorem kinetic_smooth : ContDiff ℝ ∞ (kinetic (V := V) L m) := by
  unfold kinetic
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul ?_
  have h : ContDiff ℝ ∞ (fun z : J n H V => form L z i j) := by unfold form; fun_prop
  exact h.inner ℝ h

theorem form_rate (z v : J n H V) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => form L (z + t • v) i j)
      (linear L z v i j - linear L z v j i) 0 := by
  have hd (a b : H) : HasDerivAt (fun t : ℝ => a + t • b) b 0 :=
    ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a |>.congr_deriv (by simp)
  have hb := (L.br.hasFDerivAt.comp_hasDerivAt 0 (hd (z.1.1 i) (v.1.1 i))).clm_apply
    (hd (z.1.1 j) (v.1.1 j))
  have ht := ((hd ((z.2 i).1 j) ((v.2 i).1 j)).sub (hd ((z.2 j).1 i) ((v.2 j).1 i))).add hb
  simp only [zero_smul,add_zero,Function.comp_apply] at ht
  refine ht.congr_deriv ?_
  unfold linear
  rw [L.skew (v.1.1 i)]
  abel


omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem form_alt (z : J n H V) (i j : Fin n) : form L z j i = - form L z i j := by
  rw [form,form,L.skew (z.1.1 j)]
  abel

def work (z v : J n H V) (i j : Fin n) := ⟪raised L m z i j,linear L z v i j⟫_ℝ

theorem pair_rate (z v : J n H V) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (m i*m j / 4) *
      ⟪form L (z+t•v) i j,form L (z+t•v) i j⟫_ℝ)
      (work L m z v i j / 2 + work L m z v j i / 2) 0 := by
  have d := form_rate L z v i j
  apply ((d.inner ℝ d).const_mul _).congr_deriv
  simp only [zero_smul,add_zero,work,raised,real_inner_smul_left]
  rw [form_alt L z i j,inner_neg_left,real_inner_comm (form L z i j) (_ - _),inner_sub_right]
  ring

/-- The factor 1/4 is cancelled by the two equal factors and the
two orders of the antisymmetric index pair. -/
theorem first (z v : J n H V) :
    fderiv ℝ (kinetic L m) z v = ∑ i, ∑ j, work L m z v i j := by
  have hd : HasDerivAt (fun t : ℝ => z+t•v) v 0 :=
    ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z |>.congr_deriv (by simp)
  have hk := ((kinetic_smooth (V := V) L m).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [zero_smul,add_zero] at hk
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => pair_rate L m z v i j
  refine (hk.unique hh).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => work L m z v j i)]
  ring

def unit (j : Fin n) (v : H) : Fields n H V := (Pi.single j v,0)

theorem field_part (z : J n H V) (j : Fin n) (a : H) :
    fderiv ℝ (kinetic L m) z (unit j a,0) =
      - ∑ i, ⟪L.br (z.1.1 i) (raised L m z i j),a⟫_ℝ := by
  rw [first,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [work,linear,unit,Pi.single_eq_same,Pi.zero_apply,Prod.fst_zero,zero_add]
    exact eq_neg_of_add_eq_zero_right (L.invariant _ _ _)
  · intro k _ hk
    simp [work,linear,unit,hk]
  · simp

theorem grad_part (z : J n H V) (i j : Fin n) (a : H) :
    fderiv ℝ (kinetic L m) z (slot i (unit j a)) = ⟪raised L m z i j,a⟫_ℝ := by
  rw [first,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [work,linear,unit,slot]
    · intro k _ hk
      simp [work,linear,unit,slot,hk]
    · simp
  · intro k _ hk
    simp [work,linear,unit,slot,hk]
  · simp


end
end FromAxioms.YangMills

/-! ## The Euler derivative in a connection direction -/
namespace FromAxioms.YangMills
noncomputable section
open FieldAction FieldEuler FieldNoether
open scoped ContDiff InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Algebra H) (m : Fin n → ℝ)
variable {u : X n → Fields n H V} {M : J n H V → ℝ}

def connection (u : X n → Fields n H V) (i : Fin n) (x : X n) := (u x).1 i

def project (i : Fin n) : Fields n H V →L[ℝ] H :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → H) V)

theorem connection_smooth (hu : ContDiff ℝ ∞ u) : Smooth (connection u) :=
  fun i => (project (H := H) (V := V) i).contDiff.comp hu

theorem raised_jet (hu : ContDiff ℝ ∞ u) (i j : Fin n) (x : X n) :
    raised L m (jet u x) i j = P L m (connection u) i j x := by
  have e (a b : Fin n) : shift (connection u a) b x = (fderiv ℝ u x (axis b)).1 a :=
    congrArg (fun f => f (axis b))
      (((project a).hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv)
  simp only [raised,P,Pi.smul_apply,F,e]
  rfl

theorem momentum_deriv (hu : ContDiff ℝ ∞ u) (i j : Fin n) (x : X n) (a : H) :
    fderiv ℝ (momentum (kinetic L m) u i) x (axis i) (unit j a) =
      ⟪shift (P L m (connection u) i j) i x,a⟫_ℝ := by
  have he : (fun y => momentum (kinetic L m) u i y (unit j a)) =
      fun y => ⟪P L m (connection u) i j y,a⟫_ℝ := by
    funext y
    rw [momentum,ContinuousLinearMap.comp_apply,grad_part,raised_jet L m hu]
  have hm := (momentum_smooth (kinetic_smooth L m) hu i).differentiable (by simp) x
  have hp := (P_smooth L m (connection_smooth hu) i j).differentiable (by simp) x
  have h := congrArg (fun f => fderiv ℝ f x (axis i)) he
  rw [fderiv_clm_apply hm (differentiableAt_const _),fderiv_inner_apply ℝ hp
    (differentiableAt_const _)] at h
  simpa [shift] using h

theorem kinetic_euler (hu : ContDiff ℝ ∞ u) (j : Fin n) (x : X n) (a : H) :
    euler (kinetic L m) u x (unit j a) = -⟪divergence L m (connection u) j x,a⟫_ℝ := by
  rw [euler,sub_apply,sum_apply,partialField,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (kinetic L m) (jet u x) (unit j a,0) - _ = _
  rw [field_part]
  simp only [momentum_deriv L m hu,raised_jet L m hu,divergence,D,sum_inner,inner_add_left,
    Finset.sum_add_distrib]
  simp only [jet,connection]
  abel


theorem euler_add {K : J n H V → ℝ} (hk : ContDiff ℝ ∞ K) (hm : ContDiff ℝ ∞ M)
    (hu : ContDiff ℝ ∞ u) (x : X n) : euler (K+M) u x = euler K u x + euler M u x := by
  have hf (z) := fderiv_add (hk.differentiable (by simp) z) (hm.differentiable (by simp) z)
  have hp (i : Fin n) : momentum (K+M) u i = momentum K u i + momentum M u i := by
    funext y
    apply ContinuousLinearMap.ext
    intro a
    simp only [Pi.add_apply,momentum,ContinuousLinearMap.comp_apply,hf,add_apply]
  have hd (i : Fin n) := fderiv_add ((momentum_smooth hk hu i).differentiable (by simp) x)
    ((momentum_smooth hm hu i).differentiable (by simp) x)
  apply ContinuousLinearMap.ext
  intro a
  simp only [euler,partialField,add_apply,sub_apply,sum_apply,ContinuousLinearMap.comp_apply,
    hf,hp,hd,Finset.sum_add_distrib]
  abel

/-- The matter source is the variational derivative with respect to the
connection. This definition includes matter terms with derivative couplings. -/
def source [CompleteSpace H] (M : J n H V → ℝ) (u : X n → Fields n H V) (j : Fin n) (x : X n) : H :=
  (InnerProductSpace.toDual ℝ H).symm ((euler M u x).comp
    ((ContinuousLinearMap.inl ℝ (Fin n → H) V).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => H) j)))

theorem source_pair [CompleteSpace H] (j : Fin n) (x : X n) (a : H) :
    ⟪source M u j x,a⟫_ℝ = euler M u x (unit j a) :=
  InnerProductSpace.toDual_symm_apply

theorem equation [CompleteSpace H] (hm : ContDiff ℝ ∞ M) (hu : ContDiff ℝ ∞ u)
    (hs : Stationary (kinetic L m + M) u) :
    Equation L m (connection u) (source M u) := by
  intro j x
  apply ext_inner_right ℝ
  intro a
  have he := (stationary_iff ((kinetic_smooth L m).add hm) hu).mp hs x
  change euler (kinetic L m + M) u x = 0 at he
  rw [euler_add (kinetic_smooth L m) hm hu] at he
  have ht := congrArg (fun f : Fields n H V →L[ℝ] ℝ => f (unit j a)) he
  rw [source_pair]
  simp only [add_apply,kinetic_euler L m hu,zero_apply] at ht
  linarith


/-- Stationarity also guarantees that the canonical translation currents
of the two terms exchange equal and opposite four-momentum. -/
theorem stress_balance {K : J n H V → ℝ} (hk : ContDiff ℝ ∞ K)
    (hm : ContDiff ℝ ∞ M) (hu : ContDiff ℝ ∞ u) (hs : Stationary (K+M) u)
    (j : Fin n) (x : X n) :
    div (stress K u j) x + div (stress M u j) x = 0 ∧ div (stress (K+M) u j) x = 0 := by
  have ht : ContDiff ℝ ∞ (K+M) := hk.add hm
  have he := (stationary_iff ht hu).mp hs x
  rw [stress_identity ht hu,he,zero_apply,neg_zero,stress_identity hk hu,stress_identity hm hu]
  rw [euler_add hk hm hu] at he
  rw [← neg_add,← add_apply,he,zero_apply,neg_zero]
  exact ⟨rfl,rfl⟩

/-- The Yang–Mills equation, the covariant continuity equation and the
combined stress law from stationarity of one action. -/
theorem from_action [CompleteSpace H] (hm : ContDiff ℝ ∞ M) (hu : ContDiff ℝ ∞ u)
    (hs : Stationary (kinetic L m + M) u) :
    Equation L m (connection u) (source M u) ∧
    (∀ x, ∑ j, D L (connection u) j (source M u j) x = 0) ∧
    ∀ j x, div (stress (kinetic L m) u j) x + div (stress M u j) x = 0 ∧
      div (stress (kinetic L m + M) u j) x = 0 := by
  have eq := equation L m hm hu hs
  exact ⟨eq,conserved L m (connection_smooth hu) eq,
    stress_balance (kinetic_smooth L m) hm hu hs⟩


end
end FromAxioms.YangMills

/-! ## Invariance under space-dependent infinitesimal gauge transformations -/
namespace FromAxioms.YangMills
noncomputable section
open FieldAction FieldEuler FieldNoether
open scoped ContDiff InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Algebra H) (m : Fin n → ℝ)
variable {u : X n → Fields n H V} {ξ : X n → H}

def gauge (u : X n → Fields n H V) (ξ : X n → H) (x : X n) : Fields n H V :=
  (fun i => D L (connection u) i ξ x,0)

theorem gauge_smooth (hu : ContDiff ℝ ∞ u) (hξ : ContDiff ℝ ∞ ξ) :
    ContDiff ℝ ∞ (gauge L u ξ) :=
  (contDiff_pi.mpr fun i => D_smooth L (connection_smooth hu) hξ i).prodMk contDiff_const

theorem gauge_linear (hu : ContDiff ℝ ∞ u) (hξ : ContDiff ℝ ∞ ξ) (i j : Fin n) (x : X n) :
    linear L (jet u x) (jet (gauge L u ξ) x) i j =
      D L (connection u) i (D L (connection u) j ξ) x := by
  have h := ((project (H := H) (V := V) j).hasFDerivAt.comp x
    ((gauge_smooth L hu hξ).differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun f => f (axis i) + L.br ((u x).1 i) ((gauge L u ξ x).1 j)) h.symm

/-- In the gauge direction δA = Dξ the variation of F is [F,ξ]. -/
theorem gauge_curvature (hu : ContDiff ℝ ∞ u) (hξ : ContDiff ℝ ∞ ξ) (i j : Fin n) (x : X n) :
    HasDerivAt (fun t : ℝ => form L (jet u x + t • jet (gauge L u ξ) x) i j)
      (L.br (F L (connection u) i j x) (ξ x)) 0 := by
  rw [← curvature L (connection_smooth hu) hξ,← gauge_linear L hu hξ,← gauge_linear L hu hξ]
  exact form_rate ..

theorem gauge_invariant (hu : ContDiff ℝ ∞ u) (hξ : ContDiff ℝ ∞ ξ) (x : X n) :
    variation (kinetic L m) u (gauge L u ξ) x = 0 := by
  rw [variation,first]
  let f := work L m (jet u x) (jet (gauge L u ξ) x)
  have he (i j : Fin n) : f i j = - f j i := by
    simp only [f,work,gauge_linear L hu hξ,raised_jet L m hu]
    rw [P_alt L m j i,Pi.neg_apply,inner_neg_left,neg_neg]
    apply sub_eq_zero.mp
    rw [← inner_sub_right,curvature L (connection_smooth hu) hξ,P,Pi.smul_apply,real_inner_smul_left]
    have hz := L.invariant (F L (connection u) i j x) (F L (connection u) i j x) (ξ x)
    rw [self_br,inner_zero_left,zero_add] at hz
    rw [hz,mul_zero]
  change ∑ i, ∑ j, f i j = 0
  apply cancel_neg
  conv_lhs => arg 1; rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (he _ _).symm


end
end FromAxioms.YangMills
