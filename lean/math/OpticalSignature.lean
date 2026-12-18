import math.OpticalRemainder

/-!
# Lorentz signature and the normalized optical laws in the wave chart
-/
namespace Theory.WKB
noncomputable section
open Matrix Curvature Maxwell FieldOptics CurvedMaxwell
open Retarded Poynting MaxwellPotential Hyperbolic Filter Set Topology
open scoped ContDiff
open Electrodynamics Sum

open OpticalPhase MaxwellOptics

def spatialPart (u : Fin 4 → ℝ) : Space := fun i => u i.succ

theorem positive_dual {Z W : Mat} (h : Z * W = 1) {x : Space} (hx : x ≠ 0) :
    0 < x ⬝ᵥ dual Z W *ᵥ x := by
  have hz := nonsingular h
  have hw : x ᵥ* W ≠ 0 := by
    intro e
    have g := congrArg (fun y => y ᵥ* Z) e
    simp only [vecMul_vecMul,mul_eq_one_comm.mp h,vecMul_one,zero_vecMul] at g
    exact hx g
  rw [dual,smul_mulVec,dotProduct_smul,← mulVec_mulVec,dotProduct_mulVec,
    mulVec_transpose,smul_eq_mul]
  exact mul_pos (sq_pos_of_ne_zero hz)
    ((squared_nonneg _).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hw)))

namespace Chart
variable (C : Chart)

theorem metric_pair (p : Event) (u v : Fin 4 → ℝ) :
    OpticalPhase.pair (C.q.map (sample (point p))) u v =
      (C.l p)⁻¹ * (u 0 * v 0 - spatialPart u ⬝ᵥ
        dual (C.frame.Z p) (C.frame.W p) *ᵥ spatialPart v) := by
  have e (i j : Four) : sample (point p) (C.q (number i) (number j)) =
      inverse (C.l p) (C.frame.Z p) (C.frame.W p) i j :=
    congrArg (fun M : Tensor => M i j) (C.upper_metric p)
  have a : OpticalPhase.pair (C.q.map (sample (point p))) u v =
      ∑ i : Four, ∑ j : Four, inverse (C.l p) (C.frame.Z p) (C.frame.W p) i j *
        (u (number i) * v (number j)) := by
    unfold OpticalPhase.pair
    simp only [Matrix.map_apply,← e]
    rw [← number.sum_comp (fun i => ∑ j, sample (point p) (C.q i j) * (u i * v j))]
    exact Finset.sum_congr rfl fun i _ =>
      (number.sum_comp (fun j => sample (point p) (C.q (number i) j) * (u (number i) * v j))).symm
  rw [a]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,inverse,CurvedMaxwell.split,
    Matrix.smul_apply,smul_eq_mul,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,Matrix.zero_apply,Matrix.neg_apply,one_apply_eq,zero_mul,mul_zero,
    mul_one,add_zero,zero_add,Finset.sum_const_zero,show number (inl ()) = 0 from rfl,
    show ∀ i, number (inr i) = i.succ from fun _ => rfl]
  simp only [spatialPart,mulVec,dotProduct,mul_add,Finset.mul_sum,mul_neg,neg_mul,
    Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lorentz (x : Pt 4) : Lorentz (C.q.map (sample x)) := by
  obtain ⟨p,rfl⟩ := point_onto x
  let t : Fin 4 → ℝ := Pi.single 0 1
  have h (v) : OpticalPhase.pair (C.q.map (sample (point p))) t v = (C.l p)⁻¹ * v 0 := by
    have z : spatialPart t = 0 := by ext i; simp [spatialPart,t]
    rw [C.metric_pair,z,zero_dotProduct,sub_zero,show t 0 = 1 by simp [t],one_mul]
  refine ⟨t,?_,fun w hw ht => ?_⟩
  · rw [h,show t 0 = 1 by simp [t],mul_one]
    exact inv_pos.mpr (C.pos p)
  rw [h] at ht
  have z := (mul_eq_zero.mp ht).resolve_left (inv_ne_zero (C.pos p).ne')
  have hn : spatialPart w ≠ 0 := by
    intro e
    apply hw
    ext i
    refine Fin.cases z (fun j => ?_) i
    exact congrFun e j
  rw [C.metric_pair,z,zero_mul,zero_sub]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (C.pos p))
    (neg_neg_of_pos (positive_dual (C.frame.inv p) hn))

theorem principal_at {k : Co 4} {F : Two} (h : Principal C.q k F) (x : Pt 4) :
    Principal (C.q.map (sample x)) (sample x ∘ k) (F.map (sample x)) := by
  refine ⟨?_,fun i j l => ?_,fun d => ?_⟩
  · ext i j
    have e : F j i = -F i j := congrArg (fun M : Two => M i j) h.skew
    simp [e]
  · simpa only [exteriorSymbol,map_zero,map_add,map_mul,Function.comp_apply,Matrix.map_apply]
      using congrArg (sample x) (h.bianchi i j l)
  simpa only [contract,OpticalPhase.pair,map_zero,map_sum,map_mul,Function.comp_apply,
    Matrix.map_apply] using congrArg (sample x) (h.source d)

/-- A nonzero wave normal in the characteristic variety has nonvanishing
time component. There is no global choice of a polarization in this input. -/
theorem time_regular {k : Co 4} {F : Two} (h : Principal C.q k F)
    (hk : ∀ x, sample x ∘ k ≠ 0) (hf : ∀ x, F.map (sample x) ≠ 0) (x : Pt 4) :
    sample x (k 0) ≠ 0 := by
  obtain ⟨p,rfl⟩ := point_onto x
  let u := sample (point p) ∘ k
  have hu : u ≠ 0 := hk _
  have ha := C.principal_at h (point p)
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hu
  obtain ⟨v,hv⟩ := factor (k:=u) (r:=r) (isUnit_iff_ne_zero.mpr hr) ha.skew ha.bianchi
  have hF : RegularWave (F.map (sample (point p))) := by
    intro z hz
    by_contra e
    exact hf _ (Matrix.ext fun i j => (mul_eq_zero.mp (hz i j)).resolve_left e)
  have z := characteristic _ ha hF hv
  rw [C.metric_pair] at z
  intro e
  have t : u 0 = 0 := e
  have hn : spatialPart u ≠ 0 := by
    intro l
    apply hu
    ext i
    exact Fin.cases t (fun j => congrFun l j) i
  have hz := (mul_eq_zero.mp z).resolve_left (inv_ne_zero (C.pos p).ne')
  change u 0 * u 0 - _ = 0 at hz
  rw [t,zero_mul,zero_sub,neg_eq_zero] at hz
  exact (positive_dual (C.frame.inv p) hn).ne' hz




end Chart

end
end Theory.WKB
