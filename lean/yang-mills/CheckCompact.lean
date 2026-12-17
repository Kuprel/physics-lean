import CheckTime
import FromAxioms.SchwartzApprox

/-!
# A bounded-region test for the continuum mass gap

The local observables are polynomials in the actual fields on the Wightman
domain. Compact smearing is sufficient for cyclicity. The operations in
the real-time test preserve bounded localization, with a radius depending
on the finite collection of translates. No uniform radius is assumed.

The gap is equivalent to a common time bound across all such observables.
This file does not establish that uniform bound.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open FromAxioms MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

section
variable {T : Hierarchy C}

theorem append_vector (T : Hierarchy C) (l r : Word T) :
    T.theory.fields.vector (l ++ r) = product T l (T.theory.fields.vector r) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,f⟩ := p
    rw [List.cons_append, FieldSystem.vector, product, Module.End.mul_apply, ih]

/-- Continuity in one slot, even with a field product on its left.
The product may be unbounded on the ambient Hilbert space. -/
theorem insertion_continuous (h : T.Reconstructed) (l r : Word T) (a : T.labels.carrier) :
    Continuous (fun f : YangMills.TestFunction =>
      (T.theory.fields.vector (l ++ (a,f)::r)).val) := by
  let S := T.theory.fields
  let v := S.vector r
  let F : YangMills.TestFunction →ₗ[ℂ] T.H.carrier :=
    S.domain.subtype.comp ((product T l).comp ((S.field a).flip v))
  have c : Continuous F := by
    apply SchwartzApprox.norm_continuous
    intro f
    let w := product T l (S.field a f v)
    have e : (fun g => ⟪F g,F f⟫_ℂ) = fun g =>
        ⟪(S.field a g v).val,(reversed T l w).val⟫_ℂ := by
      funext g
      exact product_pair h l (S.field a g v) w
    rw [e]
    exact (h.axioms.w1.domain.tempered a v).inner continuous_const
  simp_rw [append_vector, FieldSystem.vector]
  exact c

def CompactWord (T : Hierarchy C) (w : Word T) :=
  ∀ p ∈ w, HasCompactSupport ⇑p.2

theorem compact_inside {w : Word T} (k : CompactWord T w) : ∃ R : ℝ, 0 < R ∧ Inside T R w := by
  induction w with
  | nil => exact ⟨1,zero_lt_one,fun _ h => by simp at h⟩
  | cons p w ih =>
    obtain ⟨r,hr,h⟩ := ih (fun _ a => k _ (List.mem_cons_of_mem _ a))
    obtain ⟨b,hb⟩ := (show IsCompact (tsupport p.2) from k p List.mem_cons_self).isBounded.subset_closedBall 0
    refine ⟨r + 2*|b|,by positivity,fun q hq x hx d => ?_⟩
    rcases List.mem_cons.mp hq with rfl|m
    · have u := hb hx
      rw [Metric.mem_closedBall,dist_zero_right] at u
      have a : |time x| ≤ ‖x‖ := PiLp.norm_apply_le x timeAxis
      have c : |x d.castSucc| ≤ ‖x‖ := PiLp.norm_apply_le x d.castSucc
      linarith only [a,c,u,le_abs_self b,hr]
    have t := h q m hx d
    linarith only [t,abs_nonneg b]

end

section
variable {T : Hierarchy C}

/-- Compactly smeared words suffice for cyclicity. This gives a
density statement without prescribing a common radius. -/
theorem compact_cyclic (h : T.Reconstructed) :
    Dense (Submodule.span ℂ {x : T.H.carrier | ∃ w : Word T, CompactWord T w ∧
      x = (T.theory.fields.vector w).val} : Set T.H.carrier) := by
  let M := Submodule.span ℂ {x : T.H.carrier | ∃ w : Word T, CompactWord T w ∧
      x = (T.theory.fields.vector w).val}
  have all (r l : Word T) (k : CompactWord T l) :
      (T.theory.fields.vector (l ++ r)).val ∈ M.topologicalClosure := by
    induction r generalizing l with
    | nil =>
      rw [List.append_nil]
      exact M.le_topologicalClosure (Submodule.subset_span ⟨l,k,rfl⟩)
    | cons p r ih =>
      obtain ⟨a,f⟩ := p
      have t := (insertion_continuous h l r a).continuousAt.tendsto.comp
        (SchwartzApprox.converges f)
      refine M.isClosed_topologicalClosure.mem_of_tendsto t (Eventually.of_forall ?_)
      intro m
      let p := (a,SchwartzApprox.truncate f m)
      have b : CompactWord T (l ++ [p]) := by
        refine List.forall_mem_append.mpr ⟨k,?_⟩
        intro q hq
        rw [List.mem_singleton.mp hq]
        exact SchwartzApprox.compact_truncate f m
      change (T.theory.fields.vector (l ++ p :: r)).val ∈ M.topologicalClosure
      simpa only [List.append_assoc,List.singleton_append] using ih _ b
  have y : T.theory.fields.domain ≤ M.topologicalClosure := by
    rw [h.axioms.w1.domain.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact all w [] (fun _ e => by simp at e)
  intro v
  exact closure_minimal y M.isClosed_topologicalClosure (h.axioms.w1.domain.denseDomain v)

theorem compact_detect (h : T.Reconstructed) {u : ℝ} (nz : (spectrum T).cut u ≠ 0) :
    ∃ w : Word T, CompactWord T w ∧ ∃ c : ℂ, (c = 1 ∨ c = Complex.I) ∧
      (spectrum T).cut u (signal T w c) ≠ 0 := by
  by_contra! invisible
  let P := (spectrum T).cut u
  have k : Submodule.span ℂ {x : T.H.carrier | ∃ w : Word T, CompactWord T w ∧
      x = (T.theory.fields.vector w).val} ≤ LinearMap.ker P.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,m,rfl⟩
    change P (T.theory.fields.vector w).val = 0
    rw [← product_vector T]
    have a := invisible w m 1 (Or.inl rfl)
    have b := invisible w m Complex.I (Or.inr rfl)
    rw [cut_signal h, map_one, one_smul,one_smul] at a
    rw [cut_signal h,Complex.conj_I, neg_smul,← sub_eq_add_neg,← smul_sub] at b
    have e := sub_eq_zero.mp ((smul_eq_zero.mp b).resolve_left Complex.I_ne_zero)
    rw [← e,← two_smul ℂ] at a
    exact (smul_eq_zero.mp a).resolve_left two_ne_zero
  apply nz
  apply ContinuousLinearMap.ext
  intro v
  have cl : IsClosed (LinearMap.ker P.toLinearMap : Set T.H.carrier) :=
    isClosed_eq P.continuous continuous_const
  exact closure_minimal k cl (compact_cyclic h v)

end

section
variable {T : Hierarchy C}

theorem enlarge {A : Op T} {R S : ℝ} (le : R ≤ S) (a : LocalOp T R A) :
    LocalOp T S A := by
  induction a with
  | one => exact .one
  | field x f k => exact .field x f (fun _ b d => (k b d).trans_le le)
  | mul _ _ p q => exact .mul p q
  | add _ _ p q => exact .add p q
  | smul _ _ p => exact .smul _ p

theorem shifted_region (T : Hierarchy C) (z : Spacetime) {R : ℝ}
    (f : YangMills.TestFunction) (s : tsupport f ⊆ region R) :
    tsupport (T.theory.poincare.onTests (T.theory.poincare.pureTranslation z) f) ⊆
      region (R + 2*‖z‖) := by
  intro x hx d
  have a : |time x - time z| + |x d.castSucc - z d.castSucc| < R :=
    s (shifted_support T z f hx) d
  have b : |time z| ≤ ‖z‖ := PiLp.norm_apply_le z timeAxis
  have c : |z d.castSucc| ≤ ‖z‖ := PiLp.norm_apply_le z d.castSucc
  have q (u v : ℝ) : |u| ≤ |u-v| + |v| := by simpa using abs_add_le (u-v) v
  linarith only [a,b,c,q (time x) (time z),q (x d.castSucc) (z d.castSucc)]

theorem relocated (h : T.Reconstructed) (z : Spacetime) {R : ℝ} {A : Op T}
    (a : LocalOp T R A) : LocalOp T (R + 2*‖z‖) (move h z * A * move h (-z)) := by
  induction a with
  | one => rw [mul_one,move_inverse]; exact .one
  | field x f s =>
    rw [move_field]
    exact .field _ _ (shifted_region T z f s)
  | add _ _ p q => rw [mul_add,add_mul]; exact .add p q
  | @mul X Y _ _ p q =>
    have e : move h (-z) * move h z = 1 := by simpa only [neg_neg] using move_inverse h (-z)
    have eq : move h z * (X*Y) * move h (-z) =
        (move h z * X * move h (-z)) * (move h z * Y * move h (-z)) := by
      simp only [← mul_assoc]
      rw [mul_assoc (move h z * X) (move h (-z)) (move h z), e, mul_one]
    rw [eq]
    exact .mul p q
  | smul c _ p => rw [mul_smul_comm,smul_mul_assoc]; exact .smul c p

theorem move_adjoint (h : T.Reconstructed) (z : Spacetime) :
    Paired T (move h z) (move h (-z)) := by
  intro v w
  have k := move_inner h z v (move h (-z) w)
  rw [← Module.End.mul_apply,move_inverse,Module.End.one_apply] at k
  exact k

theorem relocated_pair (h : T.Reconstructed) (z : Spacetime) {A : Op T} (a : Paired T A A) :
    Paired T (move h z * A * move h (-z)) (move h z * A * move h (-z)) := by
  intro v w
  simp only [Module.End.mul_apply]
  rw [move_adjoint h z, a, (move_adjoint h z).symm]

end

section
variable {T : Hierarchy C}

/-- The state created by a centered Hermitian polynomial in a bounded region. -/
def LocalSignal (T : Hierarchy C) (y : T.H.carrier) :=
  ∃ R : ℝ, 0 < R ∧ ∃ A : Op T, LocalOp T R A ∧ Paired T A A ∧ y = centered T (create T A)

theorem shift_centered (h : T.Reconstructed) (A : Op T) (z : Spacetime) :
    T.theory.translations.operator z (centered T (create T A)) =
      centered T (create T (move h z * A * move h (-z))) := by
  let U := T.theory.translations.operator z
  let Ω := T.theory.fields.vacuum
  have v : U Ω.val = Ω.val := by
    unfold U
    rw [← T.theory.translationCompatibility]
    exact h.axioms.w2.vacuumInvariant _
  have e : create T (move h z * A * move h (-z)) = U (create T A) := by
    unfold create
    rw [Module.End.mul_apply, move_vacuum]
    rfl
  have w := unitary_inner T z Ω.val (create T A)
  change ⟪U Ω.val, U (create T A)⟫_ℂ = _ at w
  rw [v] at w
  rw [e]
  change U (create T A - ⟪Ω.val, create T A⟫_ℂ • Ω.val) =
    U (create T A) - ⟪Ω.val,U (create T A)⟫_ℂ • Ω.val
  rw [map_sub,map_smul,v,w]

theorem translated_local (h : T.Reconstructed) {x y : T.H.carrier}
    (a : LocalSignal T x) (hy : y ∈ translates T x) : LocalSignal T y := by
  induction hy using Submodule.span_induction with
  | mem y b =>
    obtain ⟨z,rfl⟩ := b
    obtain ⟨R,p,A,m,l,rfl⟩ := a
    exact ⟨_,by positivity,_,relocated h z m,relocated_pair h z l,shift_centered h A z⟩
  | zero =>
    refine ⟨1,zero_lt_one,0,?_,?_,?_⟩
    · simpa using (LocalOp.one (T := T) (R := 1)).smul 0
    · intro v w
      simp
    simp [create,centered]
  | add u v _ _ hu hv =>
    obtain ⟨R,p,A,m,l,rfl⟩ := hu
    obtain ⟨S,q,B,n,j,rfl⟩ := hv
    refine ⟨max R S,p.trans_le (le_max_left ..),A+B,
      .add (enlarge (le_max_left ..) m) (enlarge (le_max_right ..) n),?_,?_⟩
    · intro d e
      simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,l d e,j d e]
    simp only [create,centered,LinearMap.add_apply,Submodule.coe_add,inner_add_right,add_smul]
    abel
  | smul c v _ hv =>
    obtain ⟨R,p,A,m,l,rfl⟩ := hv
    refine ⟨R,p,(c:ℂ) • A,.smul _ m,?_,?_⟩
    · intro d e
      simp only [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,inner_smul_left,
        Complex.conj_ofReal,l d e]
    rw [← Complex.coe_smul]
    simp only [create,centered,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,
      smul_sub,mul_smul]

end

section
variable {T : Hierarchy C}

theorem slow_local (h : T.Reconstructed) {τ : ℝ} (ht : 0 < τ)
    (nz : (spectrum T).cut (1/(4*τ)) ≠ 0) :
    ∃ y : T.H.carrier, LocalSignal T y ∧ y ≠ 0 ∧ ¬ Changes T τ y := by
  obtain ⟨w,k,c,_,p⟩ := compact_detect h nz
  obtain ⟨R,r,i⟩ := compact_inside k
  obtain ⟨l,m⟩ := inside_product i
  have a : LocalSignal T (signal T w c) :=
    ⟨R,r,_,.add (.smul _ l) (.smul _ m),hermitian h w c,rfl⟩
  have q : 1/(4*τ)*τ ≤ 1/4 := le_of_eq (by field_simp)
  obtain ⟨y,b,n,d⟩ := slow_probe h _ (by positivity) q p
  exact ⟨y,translated_local h a b,n,d⟩

/-- The test quantifies only over self-adjoint polynomials with bounded
support. Each polynomial can be assigned its own support radius. -/
theorem local_criterion (h : T.Reconstructed) :
    (spectrum T).Gap ↔ ∃ τ : ℝ, 0 < τ ∧ ∀ y : T.H.carrier,
      LocalSignal T y → y ≠ 0 → Changes T τ y := by
  constructor
  · rintro ⟨u,p,k⟩
    refine ⟨2/u,by positivity,?_⟩
    rintro _ ⟨_,_,A,_,_,rfl⟩ n
    apply change_of_small_cut (u := u) h (centered_orth h _) n (by positivity)
    · exact le_of_eq (by field_simp)
    rw [k,zero_apply,norm_zero,zero_pow (by decide)]
    positivity
  rintro ⟨τ,ht,b⟩
  refine ⟨1/(4*τ),by positivity,?_⟩
  by_contra nz
  obtain ⟨y,m,n,d⟩ := slow_local h ht nz
  exact d (b y m n)

/-- A gapless theory would have genuine compactly smeared Hermitian
polynomials of arbitrarily long lifetime. Every fixed radius fails
to contain a representative once the lifetime exceeds 360 times that radius. -/
theorem gapless_local (h : T.Reconstructed) (no : ¬ (spectrum T).Gap) {τ : ℝ} (ht : 0 < τ) :
    ∃ y : T.H.carrier, LocalSignal T y ∧ y ≠ 0 ∧ ¬ Changes T τ y ∧
      ∀ R : ℝ, 0 < R → (y,y) ∈ localPairs T R → τ < 360*R := by
  obtain ⟨y,m,n,d⟩ := slow_local h ht (fun e => no ⟨1/(4*τ),by positivity,e⟩)
  refine ⟨y,m,n,d,fun R hr a => ?_⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := m
  obtain ⟨t,b,q⟩ := local_change h hr a (centered_orth h _) n
  exact lt_of_not_ge (fun e => d ⟨t,⟨b.1,b.2.trans e⟩,q⟩)

end

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.compact_cyclic
#print axioms WilsonPublicCheck.compact_detect
#print axioms WilsonPublicCheck.translated_local
#print axioms WilsonPublicCheck.slow_local
#print axioms WilsonPublicCheck.local_criterion
#print axioms WilsonPublicCheck.gapless_local
