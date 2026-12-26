import physics.TransferSupport
import math.HeatGenerator
import math.StoneConverse
import math.ComplexOrbit

/-!
# The Hamiltonian of the non-Gaussian scalar bulk state

The excitation sector is the regular part of the actual reflected
positive-time completion. The real-time group has the same self-adjoint
generator as the Euclidean evolution. The gap is a lower bound. The
argument does not require an isolated one-particle mass shell.
-/
namespace Theory.ScalarHamiltonian
open ScalarTransfer TransferSupport ComplexOrbit
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht)

def motion (s : ℝ) : regular A →L[ℝ] regular A :=
  ((P A s).comp (regular A).subtypeL).codRestrict (regular A) (by
    intro x
    change P A s x.val ∈ regular A
    rcases le_or_gt s 0 with h|h
    · rw [initial A h]; exact x.property
    exact smooth A h x.val)

theorem strong (x : regular A) : Continuous (fun s => motion A s x) :=
  Continuous.subtype_mk (TransferSupport.continuous A x) _

theorem bound (s : ℝ) (x : regular A) : ‖motion A s x‖ ≤ ‖x‖ := contract A s x.val

abbrev K := ComplexOrbit.Space (regular A)
abbrev vacuum : K A := Ω (regular A)

def flow : HeatGenerator.Flow (K A) where
  T s := ComplexOrbit.lift (motion A s) (bound A s)
  zero x := by
    apply ComplexOrbit.ext
    · rfl
    · exact Subtype.ext (initial A le_rfl _)
    · exact Subtype.ext (initial A le_rfl _)
  add s u hs hu x := by
    apply ComplexOrbit.ext
    · rfl
    · exact Subtype.ext (TransferSupport.chain A hs hu _)
    · exact Subtype.ext (TransferSupport.chain A hs hu _)
  symm s := ComplexOrbit.symmetry (fun x y => TransferSupport.symmetric A s x.val y.val)
  strong x := path (a := fun _ : ℝ => vac x) continuous_const (strong A (R x)) (strong A (J x))

theorem fixed (s : ℝ) : (flow A).T s (vacuum A) = vacuum A := by
  apply ComplexOrbit.ext
  · rfl
  · exact map_zero (motion A s)
  · exact map_zero (motion A s)

theorem decay (x : K A) (hx : ⟪vacuum A,x⟫_ℂ = 0) (s : ℝ) (hs : 0 ≤ s) :
    ‖(flow A).T s x‖ ≤ Real.exp (-(1/16)*s)*‖x‖ := by
  rw [show -(1/16:ℝ)*s = -s/16 by ring]
  exact ComplexOrbit.decay (T := motion A s) (h := bound A s) (Real.exp_pos _).le
    (fun x => TransferSupport.decay A hs x.val) x hx

abbrev H := HeatGenerator.H (flow A)

theorem gap :
    (vacuum A,0) ∈ (H A).graph ∧
    (∀ x y : K A, (x,y) ∈ (H A).graph → ⟪vacuum A,x⟫_ℂ = 0 →
      1/16*‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) ∧
    (∀ r ∈ Set.Ioo (0:ℝ) (1/16), (r:ℂ) ∉ EuclideanGap.spectrum (H A)) :=
  HeatGenerator.gap (flow A) (ComplexOrbit.unit _) (fixed A) (decay A)

private theorem centered {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v x y : E} (n : ‖v‖ = 1) (h : ⟪v,y⟫_ℂ = 0) :
    ⟪v,x-⟪v,x⟫_ℂ • v⟫_ℂ = 0 ∧ ⟪x-⟪v,x⟫_ℂ • v,y⟫_ℂ = ⟪x,y⟫_ℂ := by
  constructor
  · simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,n]
  rw [inner_sub_left,inner_smul_left,h,mul_zero,sub_zero]

theorem energy {x y : K A} (p : (x,y) ∈ (H A).graph) :
    1/16 * ‖x-⟪vacuum A,x⟫_ℂ • vacuum A‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  let v := vacuum A
  let a := ⟪v,x⟫_ℂ
  let z := x - a • v
  have unit : ‖v‖ = 1 := ComplexOrbit.unit _
  have h := HeatGenerator.self_adjoint (flow A)
  have hg := LinearPMap.adjoint_graph_eq_graph_adjoint h.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp h] at hg
  have w : ⟪v,y⟫_ℂ = 0 := by
    have k := (Submodule.mem_adjoint_iff _ _).mp (hg ▸ p : (x,y) ∈ (H A).graph.adjoint)
      v 0 (gap A).1
    simpa using k
  have g : (z,y) ∈ (H A).graph := by
    simpa [z,v] using (H A).graph.sub_mem p ((H A).graph.smul_mem a (gap A).1)
  obtain ⟨e,eq⟩ := centered (x := x) unit w
  exact ((gap A).2.1 _ _ g e).trans_eq (congrArg Complex.re eq)

theorem only_vacuum (x : K A) (hx : (x,0) ∈ (H A).graph) :
    ∃ c : ℂ, x = c • vacuum A := by
  have h := energy A hx
  rw [inner_zero_right,Complex.zero_re] at h
  exact ⟨_,sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h]))⟩

theorem excitation : ∃ x : K A, x ≠ 0 ∧ ⟪vacuum A,x⟫_ℂ = 0 := by
  let _ := active A
  exact ComplexOrbit.excited

def ket (x : words ht) (s : ℝ) (hs : 0 < s) : K A :=
  pack 0 ⟨P A s (A.j x),smooth A hs (A.j x)⟩ 0

theorem euclidean (x y : words ht) {s r u : ℝ} (hs : 0 < s) (hr : 0 < r) (hu : 0 ≤ u) :
    let v := ForwardShift.rounded ((s+(u+r))/2)
    ⟪ket A x s hs,(flow A).T u (ket A y r hr)⟫_ℂ =
      (PositiveTime.pairing ht x.val (ForwardShift.T ht (v+v) y.val) : ℂ) := by
  intro v
  let z : regular A := ⟨P A s (A.j x),smooth A hs (A.j x)⟩
  let w : regular A := ⟨P A r (A.j y),smooth A hr (A.j y)⟩
  change form (pack 0 z 0) (pack 0 (motion A u w) (motion A u 0)) = _
  rw [map_zero]
  simp only [form,vac,R,J,pack,map_zero,zero_mul,inner_zero_right,inner_zero_left,
    add_zero,zero_add,sub_zero,Complex.ofReal_zero]
  change (⟪P A s (A.j x),P A u (P A r (A.j y))⟫_ℝ : ℂ) = _
  rw [TransferSupport.symmetric,← TransferSupport.chain A hu hr.le,
    ← TransferSupport.chain A hs.le (add_nonneg hu hr.le),P,
    dite_eq_left (add_pos hs (add_pos_of_nonneg_of_pos hu hr)),transfer,A.action,A.gram]
  rfl

def realTime := StoneConverse.evolutionOf (HeatGenerator.self_adjoint (flow A))

theorem generates : Stone.generator (realTime A) = H A := StoneConverse.generates _

theorem stationary (r : ℝ) : (realTime A).U r (vacuum A) = vacuum A := by
  have h : (vacuum A,0) ∈ (Stone.generator (realTime A)).graph := by
    rw [generates]; exact (gap A).1
  obtain ⟨x,hx,hv⟩ := (Stone.generator (realTime A)).mem_graph_iff.mp h
  have e (s : ℝ) : HasDerivAt (fun u => (realTime A).U u (vacuum A)) 0 s := by
    have p := Stone.schrodinger (realTime A) x s
    change x.val = vacuum A at hx
    change Stone.generator (realTime A) x = 0 at hv
    simpa only [hx,hv,map_zero,smul_zero] using p
  exact (is_const_of_deriv_eq_zero (fun s => (e s).differentiableAt)
    (fun s => (e s).deriv) r 0).trans ((realTime A).zero _)

open Filter Topology

/-- No extra orthogonal sector was introduced by adjoining the vacuum. -/
theorem total (z : K A) (h : ⟪vacuum A,z⟫_ℂ = 0)
    (p : ∀ x : words ht, ∀ s : ℝ, ∀ hs : 0 < s, ⟪ket A x s hs,z⟫_ℂ = 0) : z = 0 := by
  have f (s : ℝ) (hs : 0 < s) (y : A.H) :
      ⟪P A s y,(R z).val⟫_ℝ + (⟪P A s y,(J z).val⟫_ℝ : ℂ) * Complex.I = (0:ℂ) := by
    refine A.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    let w : regular A := ⟨P A s (A.j x),smooth A hs (A.j x)⟩
    have q := p x s hs
    change form (pack 0 w 0) z = 0 at q
    simp only [form,pack,vac,R,J,map_zero,zero_mul,zero_add,inner_zero_left,add_zero,
      sub_zero] at q
    exact q
  have g (y : regular A) :
      ⟪y.val,(R z).val⟫_ℝ + (⟪y.val,(J z).val⟫_ℝ : ℂ) * Complex.I = (0:ℂ) := by
    have hc : ContinuousAt (fun r => P A r y.val) 0 := y.property
    have a := hc.tendsto
    rw [initial A le_rfl] at a
    have b := ((a.inner (tendsto_const_nhds (x := (R z).val))).ofReal.add
      ((a.inner (tendsto_const_nhds (x := (J z).val))).ofReal.mul_const Complex.I))
    exact tendsto_nhds_unique_of_eventuallyEq (b.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioi 0,self_mem_nhdsWithin,fun s hs => f s hs y.val⟩)
  apply ComplexOrbit.ext
  · exact (ComplexOrbit.vacuum z).symm.trans h
  · have d := congrArg Complex.re (g (R z))
    simp at d
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at d
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp d))
  · have d := congrArg Complex.im (g (J z))
    simp at d
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at d
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp d))

/-- The same bulk state supplies a negative connected fourth moment
and a nonzero excited sector with an actual self-adjoint Hamiltonian. -/
theorem construction :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
      let A := build ht
      BulkState.state ht (BulkState.sample ht ^ 4) -
        3 * (BulkState.state ht (BulkState.sample ht ^ 2))^2 < 0 ∧
      (∃ x : K A, x ≠ 0 ∧ ⟪vacuum A,x⟫_ℂ = 0) ∧
      IsSelfAdjoint (H A) ∧
      (∀ x y, (x,y) ∈ (H A).graph → 0 ≤ (⟪x,y⟫_ℂ).re) ∧
      (vacuum A,0) ∈ (H A).graph ∧
      (∀ x, (x,0) ∈ (H A).graph → ∃ c : ℂ, x = c • vacuum A) ∧
      (∀ r ∈ Set.Ioo (0:ℝ) (1/16), (r:ℂ) ∉ EuclideanGap.spectrum (H A)) ∧
      Stone.generator (realTime A) = H A ∧
      (∀ s, (realTime A).U s (vacuum A) = vacuum A) := by
  obtain ⟨ε,h,p⟩ := SmearFourth.interval
  refine ⟨ε,h,fun t u => ?_⟩
  let ht := p t u
  let A := build ht
  have a := BulkState.strict ht
  exact ⟨ht,a.1.trans_lt a.2,excitation A,HeatGenerator.self_adjoint (flow A),
    fun _ _ q => le_trans (by positivity) (energy A q),(gap A).1,
    only_vacuum A,(gap A).2.2,generates A,stationary A⟩

end
end Theory.ScalarHamiltonian
