import math.LightFrontPosition

/-!
# Real transverse wave functions on a measurable set

Restriction by an indicator is a continuous contraction, so support
and reality are closed conditions. The two complementary restrictions
sum to the identity.
-/
namespace Theory.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

variable {S : Set Plane}

def mask (hs : MeasurableSet S) (x : K) : K := ((Lp.memLp x).indicator hs.nullMeasurableSet).toLp _

theorem mask_ae (hs : MeasurableSet S) (x : K) :
    ⇑(mask hs x) =ᵐ[volume] S.indicator ⇑x :=
  ((Lp.memLp x).indicator hs.nullMeasurableSet).coeFn_toLp

theorem mask_cont (hs : MeasurableSet S) : Continuous (mask hs) := by
  refine (LipschitzWith.of_dist_le_mul (K:=1) (fun x y => ?_)).continuous
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae hs x,mask_ae hs y,Lp.coeFn_sub (mask hs x) (mask hs y),
    Lp.coeFn_sub x y] with p a b c d
  rw [c,d,Pi.sub_apply,Pi.sub_apply,a,b]
  by_cases h : p ∈ S <;> simp [h]

def Supported (S : Set Plane) (x : K) := ∀ᵐ p, p ∉ S → x p = 0

theorem mask_iff (hs : MeasurableSet S) (x : K) :
    mask hs x = x ↔ Supported S x := by
  constructor
  · intro e
    have k := mask_ae hs x
    rw [e] at k
    filter_upwards [k] with p a h
    exact a.trans (indicator_of_notMem h _)
  intro h
  apply Lp.ext
  filter_upwards [mask_ae hs x,h] with p a b
  by_cases i : p ∈ S
  · exact a.trans (indicator_of_mem i _)
  exact (a.trans (indicator_of_notMem i _)).trans (b i).symm

theorem supported_closed (hs : MeasurableSet S) : IsClosed {x | Supported S x} := by
  simp only [← mask_iff hs]
  exact isClosed_eq (mask_cont hs) continuous_id

theorem supported_mask (hs : MeasurableSet S) (x : K) : Supported S (mask hs x) := by
  filter_upwards [mask_ae hs x] with p a h
  exact a.trans (indicator_of_notMem h _)

theorem star_mask (hs : MeasurableSet S) (x : K) : star (mask hs x) = mask hs (star x) := by
  apply Lp.ext
  filter_upwards [star_ae (mask hs x),mask_ae hs x,star_ae x,mask_ae hs (star x)]
    with p a b c d
  by_cases i : p ∈ S <;> simp [a,b,d,c,i]

theorem masks (hs : MeasurableSet S) (x : K) : mask hs x + mask hs.compl x = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (mask hs x) (mask hs.compl x),mask_ae hs x,mask_ae hs.compl x]
    with p a b c
  rw [a,Pi.add_apply,b,c]
  by_cases i : p ∈ S <;> simp [i]

def realPart (S : Set Plane) : Submodule ℝ K where
  carrier := {x | star x = x ∧ Supported S x}
  zero_mem' := by
    refine ⟨star_nil,?_⟩
    filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume : Measure Plane))] with p h _
    exact h
  add_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    refine ⟨by rw [star_sum,hx,hy],?_⟩
    filter_upwards [px,py,Lp.coeFn_add x y] with p a b d i
    rw [d,Pi.add_apply,a i,b i,zero_add]
  smul_mem' := by
    rintro c x ⟨hx,px⟩
    refine ⟨?_,?_⟩
    · apply Lp.ext
      have he := star_ae x
      rw [hx] at he
      filter_upwards [star_ae (c • x),Lp.coeFn_smul c x,he] with p a b d
      rw [a,b,Pi.smul_apply,Complex.real_smul,map_mul,conj_ofReal,← d]
    filter_upwards [px,Lp.coeFn_smul c x] with p a b i
    rw [b,Pi.smul_apply,a i,smul_zero]

theorem real_closed (hs : MeasurableSet S) : IsClosed (realPart S : Set K) :=
  (isClosed_eq star_cont continuous_id).inter (supported_closed hs)

theorem supported_inner {x y : K} (a : Supported S x) (b : Supported Sᶜ y) :
    ⟪x,y⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [a,b] with p hp hq
  change ⟪x p,y p⟫_ℂ = 0
  by_cases h : p ∈ S
  · rw [hq (notMem_compl_iff.mpr h),inner_zero_right]
  rw [hp h,inner_zero_left]

def realAll := realPart univ

theorem real_all {x : K} (h : star x = x) : x ∈ realAll :=
  ⟨h,ae_of_all _ fun p hp => (hp (mem_univ p)).elim⟩

theorem real_total : CyclicIsometry.Total (fun x : realAll => x.val) := by
  intro x h
  have a : x + star x ∈ realAll := real_all (by rw [star_sum,star_star,add_comm])
  have b : I • (x - star x) ∈ realAll := real_all (by
    rw [star_mul,conj_I,star_diff,star_star,neg_smul,← smul_neg,neg_sub])
  have l : ⟪x+star x,x⟫_ℂ = 0 := h ⟨_,a⟩
  have r : ⟪I • (x-star x),x⟫_ℂ = 0 := h ⟨_,b⟩
  rw [inner_smul_left,inner_sub_left,mul_eq_zero] at r
  rw [inner_add_left] at l
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp (by
    have e := r.resolve_left (by simp)
    linear_combination (l+e)/2)

end
end Theory.LightFront
