import FromAxioms.HeatGenerator
import FromAxioms.Stone

/-!
# Analytic continuation of Euclidean matrix elements

Use the same generator for a symmetric heat semigroup and a unitary
group. On the two generator domains the Cauchy–Riemann equation follows
from symmetry. Density and contraction then give holomorphy for arbitrary
Hilbert space vectors, with a continuous boundary value.
-/
namespace FromAxioms.HeatBoundary
open HeatGenerator Filter Topology Complex
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F : Flow E) (U : Stone.Flow E)

theorem integrated (x : (H F).domain) {t : ℝ} (ht : 0 ≤ t) :
    F.T t x.val = x.val - primitive F (H F x) t := by
  apply ext_inner_right ℂ
  intro z
  have h := symmetric F x (test F z ht)
  rw [H_test,inner_neg_right,inner_sub_right] at h
  change ⟪_,primitive F z t⟫_ℂ = _ at h
  rw [move] at h
  rw [F.symm,inner_sub_left,h]
  abel

theorem diff (x : (H F).domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => F.T s x.val) (-(F.T t (H F x))) t := by
  refine ((fundamental F (H F x) t).const_sub x.val).congr_of_eventuallyEq ?_
  filter_upwards [le_mem_nhds ht] with s hs using integrated F x hs

theorem graph (x : (H F).domain) {t : ℝ} (ht : 0 < t) :
    (F.T t x.val,F.T t (H F x)) ∈ (H F).graph := by
  have h : HasDerivWithinAt (fun u => F.T u (F.T t x.val)) (-(F.T t (H F x))) halfLine 0 := by
    have a := ((show HasDerivAt (fun s => F.T s x.val) _ (0+t) by
      rw [zero_add]; exact diff F x ht).comp_add_const 0 t).hasDerivWithinAt (s := halfLine)
    exact a.congr (fun u hu => (F.add u t hu ht.le x.val).symm)
      (F.add 0 t le_rfl ht.le x.val).symm
  refine (H F).mem_graph_iff.mpr ⟨⟨_,h.differentiableWithinAt⟩,rfl,?_⟩
  exact (congrArg Neg.neg (h.derivWithin unique)).trans (neg_neg _)

def lower : Set ℂ := {z | z.im < 0}

def value (x y : E) (z : ℂ) := ⟪U.U (-z.re) x,F.T (-z.im) y⟫_ℂ

omit [CompleteSpace E] in
theorem time (x y : E) (s : ℝ) :
    value F U x y s = ⟪x,U.U s y⟫_ℂ := by
  rw [Stone.move]
  simp only [value,ofReal_re,ofReal_im,neg_zero,F.zero]

omit [CompleteSpace E] in
theorem imaginary (x y : E) (s : ℝ) :
    value F U x y (-(s:ℂ)*I) = ⟪x,F.T s y⟫_ℂ := by
  simp [value,U.zero]

omit [CompleteSpace E] in
theorem continuous (x y : E) : Continuous (value F U x y) :=
  ((U.strong x).comp continuous_re.neg).inner ((F.strong y).comp continuous_im.neg)

variable (e : Stone.generator U = H F)
include e in
theorem exchange (x : (Stone.generator U).domain) (y : (H F).domain)
    (r : ℝ) {s : ℝ} (hs : 0 < s) :
    ⟪U.U r (Stone.generator U x),F.T s y.val⟫_ℂ = ⟪U.U r x.val,F.T s (H F y)⟫_ℂ := by
  have a : (U.U r x.val,U.U r (Stone.generator U x)) ∈ (H F).graph := by
    rw [← e]
    exact (Stone.generator U).mem_graph_iff.mpr
      ⟨⟨_,Stone.invariant U x r⟩,rfl,Stone.commute U x r⟩
  have b := graph F y hs
  obtain ⟨v,hv,dv⟩ := (H F).mem_graph_iff.mp a
  obtain ⟨w,hw,dw⟩ := (H F).mem_graph_iff.mp b
  have k := symmetric F v w
  change v.val = _ at hv
  change w.val = _ at hw
  change H F v = _ at dv
  change H F w = _ at dw
  rw [hv,hw,dv,dw] at k
  exact k

include e in
theorem analytic (x : (Stone.generator U).domain) (y : (H F).domain) (z : ℂ)
    (hz : z ∈ lower) : DifferentiableAt ℂ (value F U x.val y.val) z := by
  have h : 0 < -z.im := neg_pos.mpr hz
  have p := (Stone.schrodinger U x (-z.re)).hasFDerivAt.comp z
    (-Complex.reCLM).hasFDerivAt
  have q := (diff F y h).hasFDerivAt.comp z (-Complex.imCLM).hasFDerivAt
  let d := (-I)*⟪U.U (-z.re) x.val,F.T (-z.im) (H F y)⟫_ℂ
  suffices HasDerivAt (value F U x.val y.val) d z from this.differentiableAt
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_of_restrictScalars ℝ (p.inner ℂ q)
  apply ContinuousLinearMap.ext
  intro w
  change w*d = ⟪U.U (-z.re) x.val,(-w.im) • (-F.T (-z.im) (H F y))⟫_ℂ +
    ⟪(-w.re) • (-I • U.U (-z.re) (Stone.generator U x)),F.T (-z.im) y.val⟫_ℂ
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_right,inner_neg_right,
    inner_smul_left,inner_smul_left,exchange F U e x y _ h]
  simp only [ofReal_neg,map_neg,conj_ofReal,conj_I,neg_neg]
  unfold d
  conv_lhs => lhs; rw [← Complex.re_add_im w]
  ring_nf
  rw [sq,I_mul_I]
  ring

variable (b : ∀ s, 0 ≤ s → ∀ x, ‖F.T s x‖ ≤ ‖x‖)

omit [CompleteSpace E] in
include b in
theorem estimate (x y : E) {z : ℂ} (hz : z ∈ lower) :
    ‖value F U x y z‖ ≤ ‖x‖ * ‖y‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (b _ (neg_nonneg.mpr (le_of_lt hz)) y) (norm_nonneg x)

include e b in
theorem holomorphic (x y : E) : DifferentiableOn ℂ (value F U x y) lower := by
  obtain ⟨a,ha,pa⟩ := mem_closure_iff_seq_limit.mp (Stone.dense U x)
  obtain ⟨c,hc,pc⟩ := mem_closure_iff_seq_limit.mp (HeatGenerator.dense F y)
  have d : Tendsto (fun n => ‖x-a n‖*‖y‖ + ‖a n‖*‖y-c n‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul,mul_zero,zero_add] using
      (((pa.const_sub x).norm.mul_const ‖y‖).add (pa.norm.mul (pc.const_sub y).norm))
  have k : TendstoUniformlyOn (fun n => value F U (a n) (c n)) (value F U x y) atTop lower := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [d.eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    have r : value F U x y z - value F U (a n) (c n) z =
        value F U (x-a n) y z + value F U (a n) (y-c n) z := by
      simp only [value,map_sub,inner_sub_left,inner_sub_right]
      abel
    rw [dist_eq_norm,r]
    exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (estimate F U b _ _ hz)
      (estimate F U b _ _ hz))) hn
  apply k.tendstoLocallyUniformlyOn.differentiableOn _
    (isOpen_lt continuous_im continuous_const)
  exact Eventually.of_forall fun n z hz =>
    (analytic F U e ⟨_,ha n⟩ ⟨_,hc n⟩ z hz).differentiableWithinAt

end
end FromAxioms.HeatBoundary
