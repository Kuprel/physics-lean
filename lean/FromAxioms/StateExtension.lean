import FromAxioms.ChoiRank

/-!
# From probabilistic mixtures to complex linearity

The only condition on the state transformation is preservation of binary
mixtures. Pass first to weights on normalized states, then to differences,
and finally to real and imaginary Hermitian parts.
-/

namespace FromAxioms.StateExtension
noncomputable section
open Matrix Complex Choi QuantumChannels
open scoped ComplexOrder
universe u v
variable {n : Type u} {m : Type v} [Fintype n] [Fintype m]

def Density (X : Matrix n n ℂ) := X.PosSemidef ∧ X.trace = 1

/-- Only the values on normalized inputs matter. -/
structure Mixtures (f : Matrix n n ℂ → Matrix m m ℂ) : Prop where
  states : ∀ X, Density X → Density (f X)
  mix : ∀ (X Y), Density X → Density Y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    f (a • X + b • Y) = a • f X + b • f Y

variable {f : Matrix n n ℂ → Matrix m m ℂ} {A B : Matrix n n ℂ} {C D : Matrix m m ℂ}

def Ray (f : Matrix n n ℂ → Matrix m m ℂ) (A : Matrix n n ℂ) (C : Matrix m m ℂ) :=
  (A = 0 ∧ C = 0) ∨ ∃ (t : ℝ) (X : Matrix n n ℂ), 0 < t ∧ Density X ∧
    A = t • X ∧ C = t • f X

omit [Fintype m] in
theorem Ray.of_density (f : Matrix n n ℂ → Matrix m m ℂ) (h : Density A) :
    Ray f A (f A) := Or.inr ⟨1,A,one_pos,h,(one_smul _ _).symm,(one_smul _ _).symm⟩

omit [Fintype m] in
theorem Ray.total (f : Matrix n n ℂ → Matrix m m ℂ) (h : A.PosSemidef) : ∃ C, Ray f A C := by
  by_cases h₀ : A = 0
  · exact ⟨0,Or.inl ⟨h₀,rfl⟩⟩
  have ht := nonneg_iff.mp h.trace_nonneg
  have he : (A.trace.re : ℂ) = A.trace := Complex.ext rfl ht.2
  have hp := ht.1.lt_of_ne fun hz => h₀ (h.trace_eq_zero_iff.mp (by rw [← he,← hz,ofReal_zero]))
  let X := A.trace.re⁻¹ • A
  have hx : Density X := by
    refine ⟨h.smul (by positivity : 0 ≤ A.trace.re⁻¹),?_⟩
    unfold X
    rw [trace_smul,real_smul,ofReal_inv,he,
      inv_mul_cancel₀ (mt h.trace_eq_zero_iff.mp h₀)]
  exact ⟨_,Or.inr ⟨A.trace.re,X,hp,hx,(smul_inv_smul₀ hp.ne' A).symm,rfl⟩⟩

theorem Ray.props (h : Ray f A C) (hf : Mixtures f) :
    A.PosSemidef ∧ C.PosSemidef ∧ C.trace = A.trace := by
  rcases h with ⟨rfl,rfl⟩|⟨t,X,ht,hx,rfl,rfl⟩
  · exact ⟨.zero,.zero,by simp⟩
  have hy := hf.states _ hx
  exact ⟨hx.1.smul ht.le,hy.1.smul ht.le,by rw [trace_smul,trace_smul,hx.2,hy.2]⟩

omit [Fintype m] in
theorem Ray.value (h : Ray f A C) : C = A.trace.re • f (A.trace.re⁻¹ • A) := by
  rcases h with ⟨rfl,rfl⟩|⟨t,X,ht,hx,rfl,rfl⟩
  · simp
  rw [trace_smul,hx.2,real_smul,mul_one,ofReal_re,inv_smul_smul₀ ht.ne']

omit [Fintype m] in
theorem Ray.smul (h : Ray f A C) {a : ℝ} (ha : 0 ≤ a) : Ray f (a • A) (a • C) := by
  rcases ha.eq_or_lt with rfl|hp
  · exact Or.inl ⟨zero_smul _ _,zero_smul _ _⟩
  rcases h with ⟨rfl,rfl⟩|⟨t,X,ht,hx,rfl,rfl⟩
  · exact Or.inl ⟨smul_zero _,smul_zero _⟩
  exact Or.inr ⟨a*t,X,mul_pos hp ht,hx,smul_smul _ _ _,smul_smul _ _ _⟩

theorem Ray.add (h : Ray f A C) (k : Ray f B D) (hf : Mixtures f) :
    Ray f (A+B) (C+D) := by
  rcases h with ⟨rfl,rfl⟩|⟨a,X,ha,hx,rfl,rfl⟩
  · simpa using k
  rcases k with ⟨rfl,rfl⟩|⟨b,Y,hb,hy,rfl,rfl⟩
  · rw [add_zero,add_zero]
    exact Or.inr ⟨a,X,ha,hx,rfl,rfl⟩
  have hp := add_pos ha hb
  have hw : a/(a+b)+b/(a+b) = 1 := by rw [← add_div,div_self hp.ne']
  refine Or.inr ⟨a+b,(a/(a+b)) • X + (b/(a+b)) • Y,hp,⟨?_,?_⟩,?_,?_⟩
  · exact (hx.1.smul (div_pos ha hp).le).add (hy.1.smul (div_pos hb hp).le)
  · simp only [trace_add,trace_smul,hx.2,hy.2,real_smul,mul_one,← ofReal_add,hw,ofReal_one]
  · rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  · rw [hf.mix _ _ hx hy _ _ (div_pos ha hp).le (div_pos hb hp).le hw,smul_add,
      smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']


def Diff (f : Matrix n n ℂ → Matrix m m ℂ) (A : Matrix n n ℂ) (C : Matrix m m ℂ) :=
  ∃ X Y P Q, Ray f X P ∧ Ray f Y Q ∧ A = X-Y ∧ C = P-Q

theorem Diff.unique (h : Diff f A C) (k : Diff f A D) (hf : Mixtures f) : C = D := by
  obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
  obtain ⟨X',Y',P',Q',hx',hy',he,rfl⟩ := k
  have hu : X + Y' = X' + Y := sub_eq_sub_iff_add_eq_add.mp he
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [(hx.add hy' hf).value,hu,← (hx'.add hy hf).value]

theorem Diff.add (h : Diff f A C) (k : Diff f B D) (hf : Mixtures f) : Diff f (A+B) (C+D) := by
  obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
  obtain ⟨X',Y',P',Q',hx',hy',rfl,rfl⟩ := k
  exact ⟨_,_,_,_,hx.add hx' hf,hy.add hy' hf,by abel,by abel⟩

omit [Fintype m] in
theorem Diff.neg (h : Diff f A C) : Diff f (-A) (-C) := by
  obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,hy,hx,neg_sub _ _,neg_sub _ _⟩

omit [Fintype m] in
theorem Diff.smul (h : Diff f A C) (a : ℝ) : Diff f (a • A) (a • C) := by
  have hp (b : ℝ) (hb : 0 ≤ b) : Diff f (b • A) (b • C) := by
    obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
    exact ⟨_,_,_,_,hx.smul hb,hy.smul hb,smul_sub _ _ _,smul_sub _ _ _⟩
  rcases le_total 0 a with ha|ha
  · exact hp _ ha
  · simpa using (hp (-a) (neg_nonneg.mpr ha)).neg

theorem Diff.props (h : Diff f A C) (hf : Mixtures f) :
    A.IsHermitian ∧ C.trace = A.trace := by
  obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
  exact ⟨(hx.props hf).1.isHermitian.sub (hy.props hf).1.isHermitian,
    by rw [trace_sub,trace_sub,(hx.props hf).2.2,(hy.props hf).2.2]⟩

omit [Fintype m] in
theorem Diff.total [DecidableEq n] (f : Matrix n n ℂ → Matrix m m ℂ) (h : A.IsHermitian) :
    ∃ C, Diff f A C := by
  -- H = ((H+1)² - (H-1)²) / 4.
  obtain ⟨P,hp⟩ := Ray.total f (posSemidef_conjTranspose_mul_self (A+1))
  obtain ⟨Q,hq⟩ := Ray.total f (posSemidef_conjTranspose_mul_self (A-1))
  refine ⟨_,_,_,_,_,hp.smul (by norm_num : (0:ℝ) ≤ 1/4),
    hq.smul (by norm_num : (0:ℝ) ≤ 1/4),?_,rfl⟩
  rw [conjTranspose_add,conjTranspose_sub,conjTranspose_one,h.eq]
  simp only [add_mul,sub_mul,mul_add,mul_sub,one_mul,mul_one]
  module

def ExtendsAt (f : Matrix n n ℂ → Matrix m m ℂ) (A : Matrix n n ℂ) (C : Matrix m m ℂ) :=
  ∃ X Y P Q, Diff f X P ∧ Diff f Y Q ∧ A = X + I • Y ∧ C = P + I • Q

omit [Fintype m] in
theorem ExtendsAt.total [DecidableEq n] (f : Matrix n n ℂ → Matrix m m ℂ) (A : Matrix n n ℂ) :
    ∃ C, ExtendsAt f A C := by
  obtain ⟨X,Y,hx,hy,rfl⟩ := Composite.hermitian_decomposition A
  obtain ⟨P,hp⟩ := Diff.total f hx
  obtain ⟨Q,hq⟩ := Diff.total f hy
  exact ⟨_,_,_,_,_,hp,hq,rfl,rfl⟩

theorem ExtendsAt.unique (h : ExtendsAt f A C) (k : ExtendsAt f A D) (hf : Mixtures f) :
    C = D := by
  obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
  obtain ⟨X',Y',P',Q',hx',hy',he,rfl⟩ := k
  have ht := congrArg Matrix.conjTranspose he
  simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,conj_I,neg_smul,
    (hx.props hf).1.eq,(hy.props hf).1.eq,(hx'.props hf).1.eq,(hy'.props hf).1.eq] at ht
  have hr : X = X' := by
    have hu : (2:ℂ) • X = (2:ℂ) • X' := by
      rw [two_smul,two_smul]
      convert congrArg₂ (· + ·) he ht using 1 <;> abel
    exact smul_right_injective _ two_ne_zero hu
  subst X'
  have hi : Y = Y' := smul_right_injective _ I_ne_zero (add_left_cancel he)
  subst Y'
  rw [hx.unique hx' hf,hy.unique hy' hf]


theorem ExtendsAt.add (h : ExtendsAt f A C) (k : ExtendsAt f B D) (hf : Mixtures f) :
    ExtendsAt f (A+B) (C+D) := by
  obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
  obtain ⟨X',Y',P',Q',hx',hy',rfl,rfl⟩ := k
  exact ⟨_,_,_,_,hx.add hx' hf,hy.add hy' hf,by rw [smul_add,add_add_add_comm],
    by rw [smul_add,add_add_add_comm]⟩

omit [Fintype m] in
theorem ExtendsAt.real (h : ExtendsAt f A C) (t : ℝ) : ExtendsAt f (t • A) (t • C) := by
  obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,hx.smul t,hy.smul t,by rw [smul_add,smul_comm t I],
    by rw [smul_add,smul_comm t I]⟩

theorem ExtendsAt.smul (h : ExtendsAt f A C) (z : ℂ) (hf : Mixtures f) :
    ExtendsAt f (z • A) (z • C) := by
  have hi : ExtendsAt f (I • A) (I • C) := by
    obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
    exact ⟨_,_,_,_,hy.neg,hx,by rw [smul_add,smul_smul,I_mul_I,neg_one_smul,add_comm],
      by rw [smul_add,smul_smul,I_mul_I,neg_one_smul,add_comm]⟩
  have e := (h.real z.re).add (hi.real z.im) hf
  rw [← re_add_im z,add_smul,add_smul,mul_smul,mul_smul]
  simpa only [coe_smul] using e

omit [Fintype m] in
theorem Ray.extension (h : Ray f A C) : ExtendsAt f A C := by
  have z : Ray f 0 0 := Or.inl ⟨rfl,rfl⟩
  have r : Diff f A C := ⟨_,_,_,_,h,z,(sub_zero _).symm,(sub_zero _).symm⟩
  have t : Diff f 0 0 := ⟨_,_,_,_,z,z,by simp,by simp⟩
  exact ⟨_,_,_,_,r,t,by simp,by simp⟩

omit [Fintype m] in
theorem Ray.agree {Φ : Choi.Map n m} (ha : ∀ X, Density X → Φ X = f X)
    (h : Ray f A C) : Φ A = C := by
  rcases h with ⟨rfl,rfl⟩|⟨t,X,ht,hx,rfl,rfl⟩
  · exact map_zero _
  · rw [← coe_smul,map_smul,ha X hx,coe_smul]

omit [Fintype m] in
theorem Diff.agree {Φ : Choi.Map n m} (ha : ∀ X, Density X → Φ X = f X)
    (h : Diff f A C) : Φ A = C := by
  obtain ⟨X,Y,P,Q,hx,hy,rfl,rfl⟩ := h
  rw [map_sub,hx.agree ha,hy.agree ha]

variable [DecidableEq n]

/-- The action on density matrices determines the entire complex linear map. -/
theorem extension (hf : Mixtures f) :
    ∃! Φ : Choi.Map n m, (∀ X, Density X → Φ X = f X) ∧
      (∀ X, (Φ X).trace = X.trace) ∧ (∀ X, X.PosSemidef → (Φ X).PosSemidef) := by
  choose g hg using ExtendsAt.total f
  let Φ : Choi.Map n m :=
    { toFun := g
      map_add' := fun X Y => (hg _).unique ((hg X).add (hg Y) hf) hf
      map_smul' := fun z X => (hg _).unique ((hg X).smul z hf) hf }
  refine ⟨Φ,⟨fun _ h => (hg _).unique (Ray.of_density f h).extension hf,?_,?_⟩,?_⟩
  · intro X
    have h : ExtendsAt f X (Φ X) := hg X
    obtain ⟨P,Q,R,S,hp,hq,he,hg'⟩ := h
    rw [hg',he,trace_add,trace_add,trace_smul,trace_smul,(hp.props hf).2,(hq.props hf).2]
  · intro X hx
    obtain ⟨Y,hy⟩ := Ray.total f hx
    change (g X).PosSemidef
    rw [(hg X).unique hy.extension hf]
    exact (hy.props hf).2.1
  · intro Ψ h
    apply LinearMap.ext
    intro X
    have ht : ExtendsAt f X (Φ X) := hg X
    obtain ⟨P,Q,R,S,hp,hq,he,hg'⟩ := ht
    rw [hg',he,map_add,map_smul,hp.agree h.1,hq.agree h.1]


/-- It suffices to test normalized states of the joint system. -/
def Idle (Φ : Choi.Map n m) :=
  ∀ X : Matrix (n × n) (n × n) ℂ, Density X → (amplify Φ X).PosSemidef

theorem idle_iff [DecidableEq m] {Φ : Choi.Map n m} : Idle Φ ↔ CP Φ := by
  refine ⟨fun h => choi.mpr (of_idle ?_),fun h X hx => h n X hx.1⟩
  intro X hx
  obtain ⟨Y,⟨rfl,_⟩|⟨t,Z,ht,hz,rfl,_⟩⟩ := Ray.total id hx
  · have h0 : amplify Φ (0 : Matrix (n × n) (n × n) ℂ) = 0 := by
      ext i j
      simp [amplify]
    rw [h0]
    exact .zero
  · have he : amplify Φ (t • Z) = t • amplify Φ Z := by
      ext i j
      simp [amplify,← coe_smul,Matrix.submatrix_smul]
    rw [he]
    exact (h _ hz).smul ht.le

theorem channel [DecidableEq m] (hf : Mixtures f) {Φ : Choi.Map n m}
    (ha : ∀ X, Density X → Φ X = f X) (hi : Idle Φ) : IsChannel Φ := by
  refine ⟨idle_iff.mp hi,?_⟩
  intro X
  obtain ⟨Y,P,Q,R,S,hp,hq,he,rfl⟩ := ExtendsAt.total f X
  rw [he,map_add,map_smul,hp.agree ha,hq.agree ha,trace_add,trace_add,
    trace_smul,trace_smul,(hp.props hf).2,(hq.props hf).2]

abbrev trans (n : Type*) := (transposeLinearEquiv n n ℂ ℂ).toLinearMap

omit [DecidableEq n] in
theorem transpose_states : Mixtures (trans n) := by
  refine ⟨fun X hx => ⟨hx.1.transpose,(trace_transpose X).trans hx.2⟩,?_⟩
  intros
  simp only [map_add,← coe_smul,map_smul]

/-- The principal minor on (i,j) and (j,i) of the Choi matrix is minus one. -/
theorem transpose_fails (hn : 2 ≤ Fintype.card n) : ¬ Idle (trans n) := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨i,j,hij⟩ := exists_pair_ne n
  intro h
  have hps := choi.mp (idle_iff.mp h)
  let e : Fin 2 → n × n := ![(i,j),(j,i)]
  have hd := (hps.submatrix e).det_nonneg
  rw [det_fin_two] at hd
  change 0 ≤ (single i i (1:ℂ)) j j * (single j j 1) i i -
    (single i j 1) i j * (single j i 1) j i at hd
  simp [hij,Ne.symm hij] at hd
  exact one_pos.not_ge hd


end
end FromAxioms.StateExtension
