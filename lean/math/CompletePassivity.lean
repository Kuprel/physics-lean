import math.Passivity
import math.BroadcastBasis

/-!
# Complete passivity in a joint energy and population eigenbasis

By the single-copy commutation theorem, a completely passive state can be
studied in a joint eigenbasis. Degenerate levels are repeated, with no prior
equality imposed on their populations. For each finite set of copies we test
the full unitary group, including operations entangling different copies.
-/
namespace Theory.CompletePassivity
open Matrix Passivity Real
open scoped ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E p : I → ℝ}

def total (E : I → ℝ) {J : Type} [Fintype J] (x : J → I) := ∑ j, E (x j)
def joint (p : I → ℝ) {J : Type} [Fintype J] (x : J → I) := ∏ j, p (x j)

def Complete (E p : I → ℝ) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J],
    Passive (diagR (total E (J := J))) (diagR (joint p (J := J)))

def Ground (E p : I → ℝ) := ∀ i j, E i < E j → p j = 0

/-- Log normalizer α and nonnegative inverse temperature β. -/
def Canonical (E p : I → ℝ) := ∃ α β : ℝ, 0 ≤ β ∧ ∀ i, p i = exp (α - β * E i)

/-- Compare k copies of one transition with l copies of another. -/
theorem compare (h : Complete E p) (i j a b : I) (k l : ℕ)
    (e : k * (E j - E i) < l * (E b - E a)) :
    p i ^ k * p b ^ l ≤ p j ^ k * p a ^ l := by
  let X := Sum.elim (fun _ : Fin k => j) (fun _ : Fin l => a)
  let Y := Sum.elim (fun _ : Fin k => i) (fun _ : Fin l => b)
  have lt : total E X < total E Y := by
    simp [total,X,Y,Fintype.sum_sum_type]
    linarith
  have d := ordered (h (Fin k ⊕ Fin l)) X Y lt
  simp only [diagR,diagonal_apply_eq,Complex.ofReal_re] at d
  simpa [joint,X,Y,Fintype.prod_sum_type] using d

theorem one_copy (h : Complete E p) (i j : I) (lt : E i < E j) : p j ≤ p i := by
  simpa using compare h i i i j 0 1 (by simpa using lt)

theorem full (h : Complete E p) (hp : ∀ i, 0 ≤ p i) {a b : I}
    (lt : E a < E b) (hb : 0 < p b) (i : I) : 0 < p i := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((E i - E a)/(E b - E a))
  have e := compare h a i a b 1 l (by
    simpa using (div_lt_iff₀ (sub_pos.mpr lt)).mp hl)
  have ha := hb.trans_le (one_copy h a b lt)
  apply lt_of_le_of_ne (hp i)
  intro z
  rw [← z,pow_one,pow_one,zero_mul] at e
  exact (not_lt_of_ge e) (by positivity)

private theorem slopes {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hv : 0 ≤ v)
    (h : ∀ k l : ℕ, (k:ℝ)*x < l*y → (k:ℝ)*u ≤ l*v) : u*y ≤ x*v := by
  by_contra! gt
  obtain ⟨k,hk⟩ := exists_nat_gt (v*y/(u*y-x*v))
  have e := (div_lt_iff₀ (sub_pos.mpr gt)).mp hk
  let r := k*x/y
  let l := ⌊r⌋₊ + 1
  have lo : (k:ℝ)*x < l*y := (div_lt_iff₀ hy).mp (by
    simpa [l] using Nat.lt_floor_add_one r)
  have hi : (l:ℝ)*y ≤ (k:ℝ)*x + y := by
    have hf := (le_div_iff₀ hy).mp (Nat.floor_le (show 0 ≤ r by unfold r; positivity))
    unfold l
    push_cast
    linarith
  linarith only [e,mul_le_mul_of_nonneg_right (h k l lo) hy.le, mul_le_mul_of_nonneg_right hi hv]

theorem log_ratio (h : Complete E p) (hp : ∀ i, 0 < p i) {a b i j : I}
    (ab : E a < E b) (ij : E i ≤ E j) :
    (log (p i) - log (p j)) * (E b - E a) ≤ (E j - E i) * (log (p a) - log (p b)) := by
  refine slopes (sub_nonneg.mpr ij) (sub_pos.mpr ab)
    (sub_nonneg.mpr (log_le_log (hp b) (one_copy h a b ab))) ?_
  intro k l lt
  have e := log_le_log (by have := hp i; have := hp b; positivity) (compare h i j a b k l lt)
  rw [log_mul (pow_ne_zero _ (hp i).ne') (pow_ne_zero _ (hp b).ne'),
    log_mul (pow_ne_zero _ (hp j).ne') (pow_ne_zero _ (hp a).ne')] at e
  simp only [log_pow] at e
  linarith

theorem necessary (h : Complete E p) (hp : ∀ i, 0 ≤ p i) : Ground E p ∨ Canonical E p := by
  by_cases g : Ground E p
  · exact .inl g
  right
  unfold Ground at g
  push Not at g
  obtain ⟨a,b,ab,ne⟩ := g
  have pos := full h hp ab (lt_of_le_of_ne (hp b) ne.symm)
  let β := (log (p a)-log (p b))/(E b-E a)
  have hb : 0 ≤ β := div_nonneg
    (sub_nonneg.mpr (log_le_log (pos b) (one_copy h a b ab))) (sub_pos.mpr ab).le
  have ratio (i j : I) (ij : E i ≤ E j) : log (p i) - log (p j) = β * (E j - E i) := by
    apply mul_right_cancel₀ (sub_pos.mpr ab).ne'
    rw [mul_right_comm,show β*(E b-E a) = _ from div_mul_cancel₀ _ (sub_pos.mpr ab).ne',mul_comm _ (E j-E i)]
    refine le_antisymm (log_ratio h pos ab ij) ?_
    rcases ij.eq_or_lt with eq|lt
    · have r := log_ratio h pos ab eq.ge
      rw [eq] at r ⊢
      linarith
    · linarith only [log_ratio h pos lt ab.le]
  refine ⟨log (p a)+β*E a, β, hb, fun i => ?_⟩
  rw [← exp_log (pos i)]
  apply congrArg exp
  rcases le_total (E i) (E a) with e|e
  · linarith only [ratio i a e]
  · linarith only [ratio a i e]

/-- A scalar supporting inequality suffices against every unitary, since
the squared entry norms have unit row and column sums. -/
theorem certificate (g : I → ℝ) (b : ∀ i j, g i - g j ≤ (E i - E j) * p j) :
    Passive (diagR E) (diagR p) := by
  intro U hu
  let W := fun i j => ‖U i j‖ ^ 2
  have col (j : I) : ∑ i, W i j = 1 := by
    have e := congrArg (fun X : Matrix I I ℂ => X j j) hu
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,← Complex.ofReal_sum,one_apply_eq] at e
    unfold W
    exact_mod_cast e
  have row (i : I) : ∑ j, W i j = 1 := by
    have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
    have e := congrArg (fun X : Matrix I I ℂ => X i i) hv
    simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj',
      ← Complex.ofReal_pow,← Complex.ofReal_sum,one_apply_eq] at e
    unfold W
    exact_mod_cast e
  have out (i : I) : ((U * diagR p * Uᴴ) i i).re = ∑ j, W i j * p j := by
    rw [Matrix.mul_apply,Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagR,mul_diagonal,conjTranspose_apply,mul_right_comm,Complex.star_def,
      Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have rsum (f : I → ℝ) : ∑ i, ∑ j, W i j * f i = ∑ i, f i := by
    simp only [← Finset.sum_mul,row,one_mul]
  have csum (f : I → ℝ) : ∑ i, ∑ j, W i j * f j = ∑ i, f i := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,col,one_mul]
  have e : ∑ i, ∑ j, (W i j * g i - W i j * g j) ≤
      ∑ i, ∑ j, (E i * (W i j * p j) - W i j * (E j * p j)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have z : 0 ≤ W i j := sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_left (b i j) z]
  simp only [Finset.sum_sub_distrib,rsum,csum g,csum (fun j => E j * p j),sub_self] at e
  rw [mean,mean]
  simp only [out,Finset.mul_sum]
  simp only [diagR,diagonal_apply_eq,Complex.ofReal_re]
  exact sub_nonneg.mp e

theorem passive_of_ground (hp : ∀ i, 0 ≤ p i) (h : Ground E p) :
    Passive (diagR E) (diagR p) := by
  apply certificate (fun _ => 0)
  intro i j
  rw [sub_zero]
  rcases lt_or_ge (E i) (E j) with e|e
  · simp [h i j e]
  · exact mul_nonneg (sub_nonneg.mpr e) (hp j)

theorem passive_of_canonical (h : Canonical E p) : Passive (diagR E) (diagR p) := by
  obtain ⟨α,β,hb,hp⟩ := h
  rcases hb.eq_or_lt with e|e
  · subst β
    apply certificate (fun i => E i * exp α)
    intro i j
    simp [hp,sub_mul]
  · apply certificate (fun i => -p i / β)
    intro i j
    rw [← sub_div, div_le_iff₀ e]
    have a : p j * exp (β*(E j-E i)) = p i := by
      rw [hp,hp,← exp_add]
      congr 1
      ring
    have z : 0 < p j := by rw [hp]; positivity
    have b := mul_le_mul_of_nonneg_left (add_one_le_exp (β*(E j-E i))) z.le
    rw [a] at b
    linarith

theorem characterization (hp : ∀ i, 0 ≤ p i) :
    Complete E p ↔ Ground E p ∨ Canonical E p := by
  refine ⟨fun h => necessary h hp, ?_⟩
  intro h J _ _
  rcases h with g|⟨α,β,hb,e⟩
  · apply passive_of_ground (fun x => Finset.prod_nonneg (fun j _ => hp (x j)))
    intro x y lt
    by_contra ne
    have hxy (j : J) : E (y j) ≤ E (x j) := by
      by_contra! gt
      exact ne (Finset.prod_eq_zero (Finset.mem_univ j) (g _ _ gt))
    exact (not_le.mpr lt) (Finset.sum_le_sum fun j _ => hxy j)
  · apply passive_of_canonical
    refine ⟨Fintype.card J * α, β,hb,fun x => ?_⟩
    simp only [joint,total,e,← Real.exp_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]

section Matrices
variable {L J : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

def tensor (X : J → Matrix I L ℂ) : Matrix (J → I) (J → L) ℂ :=
  of fun x y => ∏ j, X j (x j) (y j)

def atSite (H : Matrix I I ℂ) (i j : J) : Matrix I I ℂ := if j = i then H else 1

def sumH (H : Matrix I I ℂ) : Matrix (J → I) (J → I) ℂ :=
  ∑ i, tensor (atSite H i)

/-- The physical definition uses the actual product state and sum of
one-site Hamiltonians. No basis or mutual commutation is stipulated. -/
def AllCopies (H ρ : Matrix I I ℂ) : Prop :=
  Passive H ρ ∧ ∀ (J : Type) [Fintype J] [DecidableEq J],
    Passive (sumH H (J := J)) (tensor (fun _ : J => ρ))

omit [Fintype I] [DecidableEq I] [DecidableEq L] in
theorem tensor_mul {M : Type} (X : J → Matrix I L ℂ) (Y : J → Matrix L M ℂ) :
    tensor X * tensor Y = tensor (fun i => X i * Y i) := by
  ext x y
  simp only [tensor,Matrix.mul_apply,of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => X i (x i) j * Y i j (y i))).symm

omit [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem tensor_adj (X : J → Matrix I L ℂ) :
    (tensor X)ᴴ = tensor (fun i => (X i)ᴴ) := by
  ext i j
  simp [tensor,conjTranspose_apply,star_prod]

omit [DecidableEq J] [Fintype I] in
theorem tensor_diagonal (d : J → I → ℝ) :
    tensor (fun i => diagR (d i)) = diagR (fun x => ∏ i, d i (x i)) := by
  ext x y
  by_cases e : x = y
  · subst y; simp [tensor,diagR]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    rw [diagR,diagonal_apply_ne _ e]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)

omit [DecidableEq J] [Fintype I] in
theorem tensor_one : tensor (fun _ : J => (1 : Matrix I I ℂ)) = 1 := by
  ext x y
  by_cases e : x = y
  · subst y; simp [tensor]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    rw [one_apply_ne e]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (one_apply_ne hi)

omit [Fintype I] in
theorem additive (E : I → ℝ) : sumH (diagR E) (J := J) = diagR (total E) := by
  have e (i : J) : atSite (diagR E) i = fun j => diagR (if j = i then E else fun _ => 1) := by
    funext j
    by_cases h : j = i <;> simp [atSite,h,diagR]
  unfold sumH
  simp only [e,tensor_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply,diagR,total,ite_apply]
  · simp [Matrix.sum_apply,diagR,diagonal_apply_ne _ h]

theorem transport {H ρ : Matrix I I ℂ} (h : Passive H ρ)
    {U : Matrix L I ℂ} (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) :
    Passive (U * H * Uᴴ) (U * ρ * Uᴴ) := by
  intro V hv
  have e : (Uᴴ * V * U)ᴴ * (Uᴴ * V * U) = 1 := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ,hu', Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V,hv,hu]
  have cyclic (Z : Matrix I I ℂ) : (U * Z * Uᴴ).trace = Z.trace := by
    rw [trace_mul_cycle,hu,Matrix.one_mul]
  have cancel (X Y : Matrix I I ℂ) : U * X * Uᴴ * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]
  have conj : V * (U * ρ * Uᴴ) * Vᴴ =
      U * (Uᴴ * V * U * ρ * (Uᴴ * V * U)ᴴ) * Uᴴ := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ,hu',Matrix.one_mul,Matrix.mul_one]
  rw [conj,cancel,cancel,cyclic,cyclic]
  exact h _ e

theorem change_basis {U : Matrix L I ℂ} (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) :
    AllCopies (U * diagR E * Uᴴ) (U * diagR p * Uᴴ) ↔ Complete E p := by
  have test (J : Type) [Fintype J] [DecidableEq J] :
      Passive (sumH (U * diagR E * Uᴴ) (J := J)) (tensor (fun _ : J => U * diagR p * Uᴴ)) ↔
        Passive (diagR (total E (J := J))) (diagR (joint p (J := J))) := by
    let V : Matrix (J → L) (J → I) ℂ := tensor (fun _ : J => U)
    have hv : Vᴴ * V = 1 := by simp only [V,tensor_adj,tensor_mul,hu,tensor_one]
    have hv' : V * Vᴴ = 1 := by simp only [V,tensor_adj,tensor_mul,hu',tensor_one]
    have b : V * diagR (joint p (J := J)) * Vᴴ = tensor (fun _ : J => U * diagR p * Uᴴ) := by
      unfold joint V
      rw [← tensor_diagonal (fun _ : J => p),tensor_adj,tensor_mul,tensor_mul]
    have a : V * diagR (total E (J := J)) * Vᴴ = sumH (U * diagR E * Uᴴ) := by
      rw [← additive,sumH,Matrix.mul_sum,Matrix.sum_mul,sumH]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold V
      rw [tensor_adj,tensor_mul,tensor_mul]
      congr 1
      funext j
      by_cases h : j = i <;> simp [atSite,h,hu']
    rw [← a,← b]
    refine ⟨fun h => ?_,fun h => transport h hv hv'⟩
    have d := transport h (U := Vᴴ) (by rw [conjTranspose_conjTranspose,hv'])
      (by rw [conjTranspose_conjTranspose,hv])
    simp only [conjTranspose_conjTranspose,← Matrix.mul_assoc,hv,Matrix.one_mul] at d
    simpa only [Matrix.mul_assoc,hv, Matrix.mul_one] using d
  refine ⟨fun h J _ _ => (test J).mp (h.2 J),fun h => ⟨transport ?_ hu hu', fun J _ _ =>
    (test J).mpr (h J)⟩⟩
  have main := h Unit
  let e : (Unit → I) ≃ I := Equiv.funUnique Unit I
  let V : Matrix I (Unit → I) ℂ := (1 : Matrix I I ℂ).submatrix (Equiv.refl I) e
  have u : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_submatrix,conjTranspose_one,submatrix_mul_equiv,
      Matrix.one_mul,submatrix_one_equiv]
  have u' : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_submatrix,conjTranspose_one,submatrix_mul_equiv,
      Matrix.one_mul,submatrix_one_equiv]
  have lift (g : I → ℝ) : V * diagR (fun x : Unit → I => g (x ())) * Vᴴ = diagR g := by
    unfold V
    rw [one_submatrix_mul,conjTranspose_submatrix,conjTranspose_one,mul_submatrix_one]
    ext x y
    change diagR (fun x : Unit → I => g (x ())) (e.symm x) (e.symm y) = _
    simp [diagR,diagonal_apply,e.symm.injective.eq_iff]
    rfl
  have r := transport main u u'
  have te : total E (J := Unit) = (fun x => E (x ())) := by funext x; simp [total]
  have tp : joint p (J := Unit) = (fun x => p (x ())) := by funext x; simp [joint]
  rw [te,tp,lift,lift] at r
  exact r

end Matrices

/-- Complete classification for arbitrary finite Hermitian Hamiltonians,
including coherences in degenerate ground spaces. -/
theorem all_copies_iff {H ρ : Matrix I I ℂ} (hh : H.IsHermitian)
    (hp : ρ.PosSemidef) (tr : ρ.trace = 1) :
    AllCopies H ρ ↔
      ∃ (U : Matrix I (Fin (Fintype.card I)) ℂ) (E p : Fin (Fintype.card I) → ℝ),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ H = U * diagR E * Uᴴ ∧ ρ = U * diagR p * Uᴴ ∧
        (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (Ground E p ∨ Canonical E p) := by
  constructor
  · intro h
    have c := Passivity.commute h.1 hh hp.isHermitian
    let F := fun i : Bool => if i then H else ρ
    have sym (i) : (F i).IsHermitian := by cases i; exact hp.isHermitian; exact hh
    have comm (i j) : Commute (F i) (F j) := by
      cases i <;> cases j
      · exact Commute.refl _
      · exact c.symm
      · exact c
      · exact Commute.refl _
    obtain ⟨U,hu,hv,d⟩ := Broadcast.simultaneous F sym comm
    have diag (i : Bool) : ∃ q, F i = U * diagR q * Uᴴ ∧ Uᴴ * F i * U = diagR q := by
      obtain ⟨a,ha⟩ := d i
      have eq : Uᴴ * F i * U = diagonal a := by
        rw [ha,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
          Matrix.mul_assoc,hu,Matrix.mul_one]
      have adj : (diagonal a)ᴴ = diagonal a := by
        rw [← eq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,(sym i).eq,
          Matrix.mul_assoc]
      have re : diagonal a = diagR (fun j => (a j).re) := by
        unfold diagR
        congr 1
        funext j
        have e := congrArg (fun Z => Z j j) adj
        simp only [conjTranspose_apply,diagonal_apply_eq,Complex.star_def] at e
        exact Complex.ext rfl (by
          have k := congrArg Complex.im e
          simp only [Complex.conj_im] at k
          simp only [Complex.ofReal_im]
          linarith)
      exact ⟨_,by rw [ha,re],eq.trans re⟩
    obtain ⟨E,he,_⟩ := diag true
    obtain ⟨p,hp',eq⟩ := diag false
    change H = _ at he
    change ρ = _ at hp'
    change Uᴴ * ρ * U = _ at eq
    have ppos : ∀ i, 0 ≤ p i := by
      have ps := hp.conjTranspose_mul_mul_same U
      rw [eq] at ps
      intro i
      simpa [diagR] using (Complex.nonneg_iff.mp (ps.diag_nonneg (i := i))).1
    have sum : ∑ i, p i = 1 := by
      have ez := congrArg Matrix.trace eq
      rw [trace_mul_cycle,hv,Matrix.one_mul,tr,diagR,trace_diagonal,← Complex.ofReal_sum] at ez
      exact_mod_cast ez.symm
    rw [he,hp'] at h
    exact ⟨U,E,p,hu,hv,he,hp',ppos,sum,necessary ((change_basis hu hv).mp h) ppos⟩
  · rintro ⟨U,E,p,hu,hv,rfl,rfl,hp',_,h⟩
    exact (change_basis hu hv).mpr ((characterization hp').mpr h)

end
end Theory.CompletePassivity
