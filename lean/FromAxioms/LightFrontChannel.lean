import FromAxioms.LightFrontModes

/-!
# Complex transverse channels

Extend a real Hilbert-space equivalence onto a region by complex
linearity. The two complementary isometries have orthogonal ranges
and the sum of their range projections is the identity.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open CyclicIsometry
open scoped ClosedSubmodule

theorem conjugate_real (A : K →ₗᵢ[ℂ] K) (a : ∀ x : realAll, star (A x) = A x) (x : K) :
    star (A x) = A (star x) := by
  let S : Submodule ℂ K := {
    carrier := {z | star (A z) = A (star z)}
    zero_mem' := by simp [star_nil]
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq,map_add,star_sum] at *
      rw [hx,hy]
    smul_mem' := by
      intro c x hx
      simp only [Set.mem_ofPred_eq,map_smul,star_mul] at *
      rw [hx] }
  have e := full real_total (S:=S)
    (isClosed_eq (star_cont.comp A.continuous) (A.continuous.comp star_cont))
    (fun y => (a y).trans (congrArg A y.property.1.symm))
  exact show x ∈ S from e.symm ▸ Submodule.mem_top

theorem supported_real {S : Set Plane} (hs : MeasurableSet S)
    (A : K →ₗᵢ[ℂ] K) (a : ∀ x : realAll, Supported S (A x)) (x : K) :
    Supported S (A x) := by
  let F : Submodule ℂ K := {
    carrier := {z | Supported S (A z)}
    zero_mem' := by
      rw [mem_ofPred_eq,map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with p h _
      exact h
    add_mem' := by
      intro x y hx hy
      rw [mem_ofPred_eq,map_add]
      filter_upwards [show Supported S (A x) from hx,show Supported S (A y) from hy,
        Lp.coeFn_add (A x) (A y)] with p b c d i
      rw [d,Pi.add_apply,b i,c i,zero_add]
    smul_mem' := by
      intro c x hx
      rw [mem_ofPred_eq,map_smul]
      filter_upwards [show Supported S (A x) from hx,Lp.coeFn_smul c (A x)] with p b d i
      rw [d,Pi.smul_apply,b i,smul_zero] }
  have e := full real_total (S:=F) ((supported_closed hs).preimage A.continuous) a
  exact show x ∈ F from e.symm ▸ Submodule.mem_top

theorem real_inner {S : Set Plane} (x y : realPart S) :
    ⟪x.val,y.val⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) := by
  have h := star_inner y.val x.val
  rw [x.property.1,y.property.1,← inner_conj_symm y.val x.val] at h
  have b := congrArg im h
  rw [conj_im] at b
  change _ = ((⟪x.val,y.val⟫_ℂ).re : ℂ)
  apply Complex.ext
  · simp
  rw [ofReal_im]
  linarith

structure Channel (S : Set Plane) where
  R : K →ₗᵢ[ℂ] K
  real : ∀ x, star (R x) = R (star x)
  support : ∀ x, Supported S (R x)
  onto : ∀ y : realPart S, ∃ x, R x = y.val

def channel {S : Set Plane} (hs : MeasurableSet S) (h : (interior S).Nonempty) :
    Channel S := by
  let E := realEquiv hs h
  have eq (x y : realAll) : ⟪x.val,y.val⟫_ℂ = ⟪(E x).val,(E y).val⟫_ℂ := by
    have k : ⟪E x,E y⟫_ℝ = ⟪x,y⟫_ℝ := LinearIsometryEquiv.inner_map_map E x y
    rw [real_inner (E x) (E y),k]
    exact real_inner (S:=univ) x y
  let e := extension (fun x : realAll => x.val) (fun x => (E x).val) real_total eq
  let R := e.choose
  have p (x : realAll) : R x = (E x).val := e.choose_spec x
  refine ⟨R,conjugate_real R (fun x => by rw [p]; exact (E x).property.1),
    supported_real hs R (fun x => by rw [p]; exact (E x).property.2),fun y => ?_⟩
  exact ⟨(E.symm y).val,by rw [p,E.apply_symm_apply]⟩

namespace Channel

variable {S : Set Plane} (A : Channel S) (B : Channel Sᶜ)

theorem disjoint (x y : K) : ⟪A.R x,B.R y⟫_ℂ = 0 := supported_inner (A.support x) (B.support y)

theorem cross (x : K) : dual A.R (B.R x) = 0 := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_dual,disjoint,inner_zero_right]

theorem cross' (x : K) : dual B.R (A.R x) = 0 := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_dual,← inner_conj_symm,disjoint,map_zero,inner_zero_right]

theorem cover (hs : MeasurableSet S) (x : K) :
    A.R (dual A.R x) + B.R (dual B.R x) = x := by
  symm
  apply sub_eq_zero.mp
  apply real_total
  intro y
  have a : mask hs y.val ∈ realPart S :=
    ⟨by rw [star_mask,y.property.1],supported_mask hs y.val⟩
  have b : mask hs.compl y.val ∈ realPart Sᶜ :=
    ⟨by rw [star_mask,y.property.1],supported_mask hs.compl y.val⟩
  obtain ⟨u,hu⟩ := A.onto ⟨_,a⟩
  obtain ⟨v,hv⟩ := B.onto ⟨_,b⟩
  have k : A.R u + B.R v = y.val := by rw [hu,hv];exact masks hs y.val
  change ⟪y.val,x - (A.R (dual A.R x) + B.R (dual B.R x))⟫_ℂ = 0
  rw [← k,inner_add_left,← inner_dual,← inner_dual]
  simp only [map_sub,map_add,dual_self,cross,cross',add_zero,zero_add,sub_self,inner_zero_right]

end Channel

end
end FromAxioms.LightFront
