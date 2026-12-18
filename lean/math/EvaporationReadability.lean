import math.EvaporationCompression
import math.EvaporationApparatus

/-!
# Accessible labels and an independent calibration test

Decorating the metric probes makes an extra label visible. The scalar
probes remain unchanged. The construction preserves the original data
needed by the comparison, but cannot pass the incoming scalar test.
The problem-specific consequence is in `problems.math.EvaporationCountermodel`.
-/

namespace Theory.EvaporationReadability
open Filter EvaporationCopies EvaporationTag EvaporationCollapse EvaporationField EvaporationGeometry
open EvaporationInput EvaporationReadout EvaporationDynamics EvaporationOrder
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {S : Setup H K J}

def phase (i j : Axis) : ℂ :=
  if i = 1 ∧ j = 0 then 1 else if i = 2 ∧ j = 0 then Complex.I else 0

/-- The two diagonal blocks use opposite orders of the metric
indices. The chart tests cannot tell them apart. -/
def decorated (O : Probes K J) : Probes K (Labels J) where
  metric n y i j := mixed (view K (J n)) (O.metric n y (min i j) (max i j))
    (O.metric n y (max i j) (min i j)) (phase i j)
  stress := (probes O).stress
  realMetric _ _ _ _ := mixed_real _ (O.realMetric _ _ _ _) (O.realMetric _ _ _ _) _
  realStress := (probes O).realStress
  weyl := (probes O).weyl

theorem readings {O : Probes K J} {D : Theory H K J} {X : Chart}
    {ψ : H} {T : Tensor} (b : Bool) (h : O.Reads D X ψ T) :
    (decorated O).Reads (theory D) X (put b ψ) T := by
  intro p hp i j
  refine ⟨?_, (reads b h p hp i j).2⟩
  have hi : X.g j i = X.g i j := by
    change Matrix.transpose X.g i j = X.g i j
    rw [X.symmetric]
  have ha : X.g (min i j) (max i j) = X.g i j ∧ X.g (max i j) (min i j) = X.g i j := by
    rcases le_total i j with he|he
    · rw [min_eq_left he,max_eq_right he,hi]; exact ⟨rfl,rfl⟩
    · rw [min_eq_right he,max_eq_left he,hi]; exact ⟨rfl,rfl⟩
  have h₀ := (h p hp (min i j) (max i j)).1
  have h₁ := (h p hp (max i j) (min i j)).1
  rw [ha.1] at h₀
  rw [ha.2] at h₁
  have he (n : ℕ) (A : Total K (Label (J n)) →L[ℂ] Total K (Label (J n))) :
      (theory D).reading n (p 0) (put b ψ) A =
        ⟪D.history n (p 0) ψ,view K (J n) (A (includeIn K (J n) b (D.history n (p 0) ψ))) b⟫_ℂ := by
    rw [Theory.reading,history_put,← extract,ContinuousLinearMap.adjoint_inner_right]
    rfl
  cases b
  · apply h₀.congr'
    filter_upwards with n
    rw [he,decorated,includeIn,(mixed_left _ _ _ _ _).1]
    rfl
  · apply h₁.congr'
    filter_upwards with n
    rw [he,decorated,includeIn,(mixed_left _ _ _ _ _).2]
    rfl

/-- At any allowed position, differences of two metric readings
supply the two off-diagonal Pauli matrices. -/
def difference (y : Spatial) (i : Axis) : Test :=
  .add (.metric y i 0) (.scale (-1) (.metric y 0 i))

theorem difference_op (O : Probes K J) (n : ℕ) (y : Spatial) (i : Axis) :
    (difference y i).operator (decorated O) n = flip (view K (J n)) (phase i 0) := by
  have he : phase 0 i = 0 := by simp [phase]
  simp only [difference,Test.operator,decorated,he,min_comm 0 i,max_comm 0 i]
  have hz : flip (view K (J n)) 0 = 0 := by simp [flip]
  rw [mixed,mixed,hz,add_zero]
  module

def bridge (y : Spatial) : Test :=
  .scale (2⁻¹) (.add (difference y 1) (.scale (-Complex.I) (difference y 2)))

theorem bridge_op (O : Probes K J) (n : ℕ) (y : Spatial) :
    (bridge y).operator (decorated O) n = block (view K (J n)) false true 1 := by
  rw [bridge,Test.operator,Test.operator,Test.operator,difference_op,difference_op,
    show phase 1 0 = 1 by simp [phase],show phase 2 0 = Complex.I by simp [phase]]
  simp only [flip,map_one,Complex.conj_I,one_smul,smul_add,smul_smul,neg_mul,neg_neg,
    mul_neg,Complex.I_mul_I]
  module

def unitTest (y : Spatial) : Bool → Bool → Test
  | false,true => bridge y
  | true,false => .adjoint (bridge y)
  | false,false => .mul (bridge y) (.adjoint (bridge y))
  | true,true => .mul (.adjoint (bridge y)) (bridge y)

theorem unit_op (O : Probes K J) (n : ℕ) (y : Spatial) (b c : Bool) :
    (unitTest y b c).operator (decorated O) n = block (view K (J n)) b c 1 := by
  cases b <;> cases c <;>
    simp only [unitTest,Test.operator,bridge_op,block_adjoint,ContinuousLinearMap.adjoint_one,
      block_comp] <;> rfl

theorem unit_far {s : ℝ} {y : Spatial} (hy : exterior s y) (b c : Bool) :
    (unitTest y b c).Far s := by
  cases b <;> cases c <;> simp only [unitTest,bridge,difference,Test.Far,hy,and_self]

section Extract
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Q : F ≃ₗᵢ[ℂ] Both E)

theorem sandwich (b c : Bool) (A B : E →L[ℂ] E) (z : ℂ) :
    block Q b c 1 ∘L (mixed Q A B z ∘L block Q c b 1) =
      block Q b b (if c then B else A) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,block_apply,one_apply_eq_self]
  cases c
  · rw [(mixed_left Q A B z _).1]
    rfl
  · rw [(mixed_left Q A B z _).2]
    rfl

theorem duplicate_sum (A : E →L[ℂ] E) :
    block Q true true A + block Q false false A = duplicate Q A := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [add_apply,block_apply,duplicate_apply] using
    (decompose Q (duplicate Q A x))

end Extract

def pick (i j : Axis) : Bool := decide (j < i)

def retrieve (y : Spatial) (i j : Axis) (b : Bool) : Test :=
  .mul (unitTest y b (pick i j)) (.mul (.metric y i j) (unitTest y (pick i j) b))

theorem retrieve_op (O : Probes K J) (n : ℕ) (y : Spatial) (i j : Axis) (b : Bool) :
    (retrieve y i j b).operator (decorated O) n = block (view K (J n)) b b (O.metric n y i j) := by
  rw [retrieve,Test.operator,Test.operator,unit_op,unit_op,Test.operator]
  simp only [decorated]
  rw [sandwich]
  rcases lt_or_ge j i with h|h
  · simp only [min_eq_right h.le,max_eq_left h.le,pick,decide_eq_true h,if_true]
  · simp only [min_eq_left h,max_eq_right h,pick,decide_eq_false (not_lt.mpr h),
      Bool.false_eq_true,if_false]

theorem retrieve_far {s : ℝ} {y : Spatial} (hy : exterior s y) (i j : Axis) (b : Bool) :
    (retrieve y i j b).Far s :=
  ⟨unit_far hy _ _,hy,unit_far hy _ _⟩

/-- Every old far field observation can still be performed exactly.
The replacement polynomial is independent of the cutoff. -/
theorem simulate (O : Probes K J) (a : Test) {s : ℝ} (ha : a.Far s) :
    ∃ q : Test, q.Far s ∧ ∀ n, q.operator (decorated O) n = a.operator (probes O) n := by
  induction a with
  | identity => exact ⟨.identity,ha,fun _ => rfl⟩
  | stress y i j => exact ⟨.stress y i j,ha,fun _ => rfl⟩
  | weyl f => exact ⟨.weyl f,ha,fun _ => rfl⟩
  | metric y i j =>
    refine ⟨.add (retrieve y i j true) (retrieve y i j false),
      ⟨retrieve_far ha i j _,retrieve_far ha i j _⟩,fun n => ?_⟩
    rw [Test.operator,Test.operator,retrieve_op,retrieve_op,duplicate_sum]
    rfl
  | add a b ih jh =>
    obtain ⟨u,hu,h⟩ := ih ha.1
    obtain ⟨v,hv,g⟩ := jh ha.2
    exact ⟨.add u v,⟨hu,hv⟩,fun n => by rw [Test.operator,Test.operator,h,g]⟩
  | mul a b ih jh =>
    obtain ⟨u,hu,h⟩ := ih ha.1
    obtain ⟨v,hv,g⟩ := jh ha.2
    exact ⟨.mul u v,⟨hu,hv⟩,fun n => by rw [Test.operator,Test.operator,h,g]⟩
  | scale c a ih =>
    obtain ⟨u,hu,h⟩ := ih ha
    exact ⟨.scale c u,hu,fun n => by rw [Test.operator,Test.operator,h]⟩
  | adjoint a ih =>
    obtain ⟨u,hu,h⟩ := ih ha
    exact ⟨.adjoint u,hu,fun n => by rw [Test.operator,Test.operator,h]⟩

theorem scalar_change {P Q : Probes K J} (he : P.weyl = Q.weyl)
    {D : Theory H K J} {X : Chart} {G : Propagator X} {ψ : H} {φ : Field} {ℏ L ε : ℝ}
    (h : P.Scalar D ℏ L ε X G ψ φ) : Q.Scalar D ℏ L ε X G ψ φ := by
  have hs : P.state D ψ = Q.state D ψ := by
    funext l n
    simp only [Probes.state,Probes.word,he]
  have hm : P.characteristic D ψ = Q.characteristic D ψ := by
    funext l n
    simp only [Probes.characteristic,hs]
  refine ⟨h.noncommuting,h.antisymmetric,?_,?_,?_,?_,?_,?_,h.equation⟩
  · rw [← hm]; exact h.moments
  · rw [← hs]; exact h.zero
  · rw [← hs]; exact h.product
  · rw [← hs]; exact h.shell
  · rw [← hm]; exact h.regular
  · rw [← hm]; exact h.mean

theorem coupled_change {P Q : Probes K J} (he : P.weyl = Q.weyl) (ht : P.stress = Q.stress)
    {D : Theory H K J} {X : Chart} {G : Propagator X} {ψ : H} {φ : Field} {T : Tensor}
    {ℏ L ε r : ℝ} (h : P.Coupled D ℏ L ε r X G ψ φ T) :
    Q.Coupled D ℏ L ε r X G ψ φ T := by
  have hs : P.stressAt D ψ = Q.stressAt D ψ := by
    funext l p i j n
    simp only [Probes.stressAt,Probes.state,Probes.word,he,ht]
  rw [Probes.Coupled,← hs]
  exact h

def modified (S : Setup H K J) : Setup (Both H) K (Labels J) :=
  { experiment S with O := decorated S.O }

def calibrate (C : Comparison S) : Comparison (modified S) where
  bath := C.bath
  κ := C.κ
  error := C.error
  size := C.size
  scene v := C.scene (original v)

theorem preserves (h : S.Admissible) : (modified S).Admissible := by
  have g := admissible h
  exact ⟨g.error,g.accuracy,g.duration,g.dense,g.pairs,g.positive,g.large,g.domain,g.prepare,
    g.balance,g.past,g.neutral,g.records,g.empty,g.radiation,g.covariance⟩

theorem comparison_valid {C : Comparison S} (h : C.Physical) :
    (calibrate C).Physical := by
  refine ⟨preserves h.setup,h.greybody,h.integrable_error,location h,?_,accounting h,radiates h⟩
  intro v
  obtain ⟨_,hs,hc,he⟩ := correspondence h v
  refine ⟨?_,scalar_change (P := (experiment S).O) (Q := (modified S).O) rfl hs,
    coupled_change (P := (experiment S).O) (Q := (modified S).O) rfl rfl hc,he⟩
  rw [original_ψ v]
  exact readings _ (h.fields (original v)).1

open EvaporationProblem in
theorem loses (h : Qualified S) : Failure (modified S) := by
  obtain ⟨⟨C,hc⟩,ι,b,hi,ht⟩ := qualified_iff.mp h
  obtain ⟨v,_⟩ := hc.setup.pairs 0
  have hv : v.ψ ≠ 0 := by intro hz; simpa [hz] using v.unit
  obtain ⟨i,hm⟩ := witness (D := S.D) id ht v.ψ hv
  exact negative_tests.mpr ⟨⟨calibrate C,comparison_valid hc⟩,
    ⟨ι,b,fun t hu => tracked (D := S.D) (fun n => (n,t)) (hi t hu),tracked (D := S.D) id ht⟩,
    .inr (.inl ⟨put false v.ψ,put false v.ψ,b i,b i,put true v.ψ,b i,hm⟩)⟩

theorem incident_eq (z : Sample) (v : Both H) (b : Bool) :
    view K (J z.1) (incident (modified S) z v) b = incident S z (v b) := by
  change view K (J z.1)
    (copyMap (S.injection z.1) ((input S.D.incoming).flow.U (-z.2) v)) b = _
  rw [copyMap_apply,input_flow]
  rfl

/-- Visibility also separates unnormalized inputs with different
outer products. Unequal norms are read with the identity probe. -/
theorem raw (h : Visible S) {u v : H} (hd : Different u v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in atTop, ∃ a : Test, a.Far s ∧
      ∀ᶠ n : ℕ in atTop, ‖Test.operator S.O n a‖ ≤ 1 ∧
        δ ≤ dist (mean S.O (incident S) a u (n,s)) (mean S.O (incident S) a v (n,s)) := by
  by_cases he : ‖u‖ = ‖v‖
  · have hn : ‖u‖ ≠ 0 := by
      intro hz
      obtain ⟨x,y,hh⟩ := hd
      simp [norm_eq_zero.mp hz,norm_eq_zero.mp (he.symm.trans hz)] at hh
    let r : ℂ := ‖u‖
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    have hu : ‖r⁻¹ • u‖ = 1 := by
      rw [norm_smul,norm_inv,show ‖r‖ = ‖u‖ by simp [r]]
      exact inv_mul_cancel₀ hn
    have hv : ‖r⁻¹ • v‖ = 1 := by rw [norm_smul,← he,← norm_smul,hu]
    have hh : ¬ ∃ c : ℂ, r⁻¹ • v = c • (r⁻¹ • u) := by
      rintro ⟨c,hc⟩
      rw [smul_comm] at hc
      have heq := smul_right_injective H (inv_ne_zero hr) hc
      have hcn : ‖c‖ = 1 := by
        rw [heq,norm_smul] at he
        exact mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm)
      obtain ⟨x,y,hh⟩ := hd
      apply hh
      rw [heq,inner_smul_left,inner_smul_right,mul_mul_mul_comm,Complex.mul_conj,
        ← Complex.sq_norm,hcn,one_pow,Complex.ofReal_one,one_mul]
    obtain ⟨δ,hδ,ht⟩ := h _ _ hu hv hh
    refine ⟨‖r‖ ^ 2 * δ,mul_pos (pow_pos (norm_pos_iff.mpr hr) _) hδ,?_⟩
    filter_upwards [ht] with s hs
    obtain ⟨a,ha,ht⟩ := hs
    refine ⟨a,ha,?_⟩
    filter_upwards [ht] with n hn'
    refine ⟨hn'.1,(mul_le_mul_of_nonneg_left hn'.2 (sq_nonneg _)).trans_eq ?_⟩
    simp only [mean,map_smul,inner_smul_left,inner_smul_right,dist_eq_norm,
      ← mul_sub,norm_mul,Complex.norm_conj,norm_inv,sq]
    field_simp [norm_ne_zero_iff.mpr hr]
  · have hi : ⟪u,u⟫_ℂ ≠ ⟪v,v⟫_ℂ := by
      intro h'
      have hm := congrArg RCLike.re h'
      simp only [inner_self_eq_norm_sq] at hm
      exact he ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm)
    refine ⟨_,dist_pos.mpr hi,.of_forall fun s =>
      ⟨.identity,trivial,.of_forall fun n => ⟨?_,?_⟩⟩⟩
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact le_rfl
    · simp only [mean,Test.operator,one_apply_eq_self,LinearIsometry.inner_map_map,le_refl]

def selectTest (y : Spatial) (c d : ℂ) : Test :=
  .add (.scale c (unitTest y false false)) (.scale d (unitTest y false true))

theorem select_op (O : Probes K J) (n : ℕ) (y : Spatial) (c d : ℂ) :
    (selectTest y c d).operator (decorated O) n = compress (view K (J n)) c d := by
  rw [selectTest,Test.operator,Test.operator,Test.operator,unit_op,unit_op]
  rfl

theorem signal (y : Spatial) (c d : ℂ) (q a : Test)
    (ha : ∀ n, q.operator (decorated S.O) n = a.operator (probes S.O) n)
    (ψ : Both H) (z : Sample) :
    mean (decorated S.O) (incident (modified S))
      (.mul (.adjoint (selectTest y c d)) (.mul q (selectTest y c d))) ψ z =
      mean S.O (incident S) a (combine c d ψ) z := by
  unfold mean
  rw [Test.operator,Test.operator,Test.operator,select_op,ha,polynomial,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply,compress_apply,duplicate_select,LinearIsometry.inner_map_map]
  simp only [combine,incident_eq,map_smul,map_add]

private theorem far_exists (s : ℝ) : ∃ y, exterior s y := by
  refine ⟨fun _ => |s/2| + 1,?_⟩
  unfold exterior
  have ht : (s / 2) ^ 2 < (|s/2| + 1) ^ 2 := by
    nlinarith [abs_nonneg (s / 2),sq_abs (s / 2)]
  exact ht.trans_le (Finset.single_le_sum (f := fun _ : Fin 3 => (|s/2| + 1)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))

/-- The extra label is distinguishable by the literal polynomial
criterion. This includes arbitrary superpositions across copies. -/
theorem visible (h : Visible S) : Visible (modified S) := by
  intro ψ χ hu _ hne
  obtain ⟨c,d,hc,hr⟩ := bounded_compression hu hne
  obtain ⟨δ,hd,hs⟩ := raw h hr
  refine ⟨δ,hd,?_⟩
  filter_upwards [hs] with s hs'
  obtain ⟨a,ha,hn⟩ := hs'
  obtain ⟨q,hq,hq'⟩ := simulate S.O a ha
  obtain ⟨y,hy⟩ := far_exists s
  have ht : (selectTest y c d).Far s := ⟨unit_far hy _ _,unit_far hy _ _⟩
  refine ⟨.mul (.adjoint (selectTest y c d)) (.mul q (selectTest y c d)),⟨ht,hq,ht⟩,?_⟩
  filter_upwards [hn] with n hn'
  rw [show (modified S).O = decorated S.O from rfl,
    signal y c d q a hq',signal y c d q a hq']
  refine ⟨?_,hn'.2⟩
  change ‖Test.operator (decorated S.O) n
    (.mul (.adjoint (selectTest y c d)) (.mul q (selectTest y c d)))‖ ≤ 1
  rw [Test.operator,Test.operator,
    Test.operator,select_op,hq',polynomial]
  exact norm_test _ hc hn'.1

/-- The scalar-field response alone is unchanged. An independent
incident scalar calibration would distinguish the unmodified copies,
contradicting their indistinguishability. -/
theorem no_source (h : S.Admissible) : ¬ EvaporationApparatus.Sourced (modified S) := by
  rintro ⟨B,hm⟩
  have ht : EvaporationSource.Laboratory.Matches (S := experiment S) B.lab := by
    intro f i j
    apply (hm f i j).congr'
    filter_upwards with z
    simp only [EvaporationSource.Laboratory.exposed,LinearIsometry.comp_apply]
    cases B.lab.probe f z.2 <;> rfl
  exact invisible h (ht.visible (admissible h))

theorem nonsymmetric (h : S.Admissible) :
    ¬ EvaporationApparatus.Symmetric (modified S).O := by
  classical
  intro hs
  have he : (difference 0 1).operator (decorated S.O) 0 = 0 := by
    have hb : (decorated S.O).metric 0 0 1 0 = (decorated S.O).metric 0 0 0 1 :=
      hs 0 0 1 0
    simp only [difference,Test.operator,hb]
    module
  rw [difference_op,show phase 1 0 = 1 by simp [phase]] at he
  let Q := view K (J 0)
  let x : EvaporationReadout.Total K (J 0) := PiLp.single 2 none S.P.vacuum
  have he' := congrArg (fun A : EvaporationReadout.Total K (Label (J 0)) →L[ℂ]
    EvaporationReadout.Total K (Label (J 0)) => Q (A (select Q true x)) false) he
  change Q (flip Q 1 (select Q true x)) false = Q 0 false at he'
  simp [flip,block_apply,select_apply,put_eq,put_ne] at he'
  have hx : ‖x‖ = 1 := by simp [x,h.radiation.normalized]
  simpa only [he',norm_zero,zero_ne_one] using hx

end
end Theory.EvaporationReadability
