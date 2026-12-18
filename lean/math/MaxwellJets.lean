import math.MaxwellCovariant

/-!
# The Maxwell operator on a germ in one chart
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
def RegularAt (u : Triplet) (p : Event) := ∀ i, ContDiffAt ℝ ∞ (u i) p
def Smooth3At (M : Array3) (p : Event) := ∀ i j, ContDiffAt ℝ ∞ (fun q => M q i j) p

variable {p : Event} {M : Array3} {u v : Triplet} {f g : Scalar}

theorem Smooth3.at_point (hm : Smooth3 M) (p) : Smooth3At M p :=
  fun i j => (hm i j).contDiffAt

theorem RegularAt.congr (hu : RegularAt u p) (he : ∀ i, v i =ᶠ[𝓝 p] u i) : RegularAt v p :=
  fun i => (hu i).congr_of_eventuallyEq (he i)

theorem Smooth3At.apply (hm : Smooth3At M p) (hu : RegularAt u p) :
    RegularAt (apply3 M u) p := by
  intro i
  change ContDiffAt ℝ ∞ (fun x => (∑ j, (fun q => M q i j) * u j) x) p
  simp only [Finset.sum_apply,Pi.mul_apply]
  exact ContDiffAt.sum fun j _ => (hm i j).mul (hu j)

theorem dir_product_at (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (d) :
    dir d (f*g) p = dir d f p * g p + f p * dir d g p := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.mul
    (hg.differentiableAt (by simp)).hasFDerivAt
  simp only [dir,h.fderiv,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem dir_sum_at {u : Triplet} (hu : RegularAt u p) (d) :
    dir d (∑ j, u j) p = ∑ j, dir d (u j) p := by
  rw [dir,fderiv_sum (fun j _ => (hu j).differentiableAt (by simp)),
    _root_.sum_apply]
  rfl

theorem eval_diff_at (hm : Smooth3At M p) (hu : RegularAt u p) (d) :
    eval3 (diff d (apply3 M u)) p =
    dmatrix d M p *ᵥ eval3 u p + M p *ᵥ eval3 (diff d u) p := by
  ext i
  have h : RegularAt (fun j => (fun x => M x i j) * u j) p :=
    fun j => (hm i j).mul (hu j)
  simp only [eval3,diff,apply3,dir_sum_at h,
    dir_product_at (hm i _) (hu _),dmatrix,of_apply,mulVec,dotProduct,
    Pi.add_apply,Finset.sum_add_distrib]

theorem curl_frame_at (hm : Smooth3At M p) (hu : RegularAt u p) :
    eval3 (rot (apply3 M u)) p = curlMatrix M p *ᵥ eval3 u p +
      ∑ k, unit k ⨯₃ (M p *ᵥ eval3 (diff (axis k) u) p) := by
  rw [eval_rot]
  simp_rw [eval_diff_at hm hu,map_add,Finset.sum_add_distrib,curl_aux]

namespace Frame
variable (F : Frame)

theorem temporal_at (hu : RegularAt u p) :
    F.Z p *ᵥ eval3 (diff T (apply3 F.W u)) p =
    F.H p *ᵥ eval3 u p + eval3 (diff T u) p := by
  rw [eval_diff_at (F.w.at_point p) hu,mulVec_add,mulVec_mulVec,mulVec_mulVec,
    F.inv,one_mulVec,H]

theorem spatial_at (hu : RegularAt u p) :
    F.Z p *ᵥ eval3 (rot (apply3 (fun q => (F.Z q)ᵀ) u)) p = F.crossTerm u p := by
  rw [curl_frame_at (F.z.transpose.at_point p) hu,mulVec_add,mulVec_mulVec,mulVec_sum]
  simp only [block_apply,crossTerm,R]

theorem regular_iff : RegularAt (apply3 F.Z u) p ↔ RegularAt u p :=
  ⟨fun h => by simpa only [F.pull] using (F.w.at_point p).apply h,
    (F.z.at_point p).apply⟩

theorem evolution_at {D B : Triplet} (hd : RegularAt D p) (hb : RegularAt B p)
    (j : Triplet) :
    EvolutionAt F j D B p ↔ EvolvesAt F.operator (F.forcing j)
      (join3 (apply3 F.Z D) (apply3 F.Z B)) p := by
  have e {x : Triplet} (hu : RegularAt x p) :
      F.Z p *ᵥ eval3 (diff T x) p =
        F.H p *ᵥ eval3 (apply3 F.Z x) p + eval3 (diff T (apply3 F.Z x)) p := by
    simpa only [F.pull] using F.temporal_at (F.regular_iff.mpr hu)
  rw [EvolutionAt,← F.multiply_iff p,← F.multiply_iff p (x:=eval3 (diff T B) p),
    e hd,e hb,mulVec_sub,mulVec_neg,F.constitutive,F.constitutive D,
    F.spatial_at (F.regular_iff.mpr hb),F.spatial_at (F.regular_iff.mpr hd),F.system_iff]

end Frame

theorem diff_local (h : ∀ i, u i =ᶠ[𝓝 p] v i) (d) :
    eval3 (diff d u) p = eval3 (diff d v) p :=
  funext fun i => (dir_local d (h i)).eq_of_nhds

theorem rot_local (h : ∀ i, u i =ᶠ[𝓝 p] v i) :
    eval3 (rot u) p = eval3 (rot v) p := by
  rw [eval_rot,eval_rot]
  simp_rw [diff_local h]


end
end Theory.CurvedMaxwell
