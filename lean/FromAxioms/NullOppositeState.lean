import FromAxioms.NullRightEntropy
import FromAxioms.NullCoherentSymbol

/-!
# Excitations confined to the opposite side

Translate the entire cut back by a fixed affine distance. A real
packet reflected to the opposite half-line gives a coherent vector
created by an operator in the commutant of every later right algebra.
The same vector works for all centers and all areas.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open RelativeGraph

theorem subspace_forward (B : Region) (C : Cut) {r : ℝ} (h : 0 ≤ r) :
    (B.moveBy C r).space ⊆ C.space := by
  rw [← B.pair_dense _ 0]
  apply closure_minimal _ C.closed
  rintro _ ⟨⟨f,g⟩,rfl⟩
  have e : (B.step r).T (B.pair C 0 (f,g)) =
      B.pair C 0 (NullWedge.advance ⟨r,h⟩ f,g) := B.forward C 0 ⟨r,h⟩ f g
  rw [← B.moved_pair,e]
  exact (B.split C 0).mem _

def shifted (C : Cut) (l : ℝ) : Cut :=
  ⟨fun y => C.height y + l,C.measurable.add_const _⟩

theorem later (B : Region) (C : Cut) {t l : ℝ} (hl : l ≤ 0) (ht : l ≤ t) :
    (B.moveBy C t).space ⊆ (shifted C l).space := by
  let D : Region := ⟨B.carrierᶜ,B.measurable.compl,B.outside,by simpa using B.inside⟩
  have ext {F G : Cut} (e : F.height = G.height) : F = G := by
    obtain ⟨f,hf⟩ := F
    obtain ⟨g,hg⟩ := G
    change f = g at e
    subst g
    rfl
  have e : B.moveBy C t = B.moveBy (D.moveBy (shifted C l) (-l)) (t-l) := by
    apply ext
    funext y
    rw [B.height,B.height,D.height]
    by_cases h : y ∈ B.carrier <;> simp [shifted,D,h]
  rw [e]
  exact (subspace_forward _ _ (sub_nonneg.mpr ht)).trans
    (subspace_forward _ _ (neg_nonneg.mpr hl))

theorem reflected_real {v : One} (hv : v ∈ base)
    (D : Cut) {u : One} (hu : u ∈ D.space) : (⟪u,D.T (star v)⟫_ℂ).im = 0 := by
  obtain ⟨x,rfl⟩ := D.T.surjective u
  have a := (mem_iff 0 _).mp ((base_mem 0 _).mp ((D.mem x).mp hu))
  have b := (mem_iff 0 _).mp ((base_mem 0 _).mp hv)
  have k := real_edge a b 0
  rw [U_zero,FT_real,LinearIsometryEquiv.inner_map_map] at k
  rw [LinearIsometryEquiv.inner_map_map]
  exact k

theorem commute_real (C : Cut) {u w : One} (h : (⟪u,w⟫_ℂ).im = 0) :
    C.W u * C.W w = C.W w * C.W u := by
  have k : (⟪w,u⟫_ℂ).im = 0 := by rw [← inner_conj_symm,conj_im,h,neg_zero]
  apply WeylConstruction.determine C.coherent C.coherent_total
  intro x
  change C.W u (C.W w (C.coherent x)) = C.W w (C.W u (C.coherent x))
  rw [group,group,WeylConstruction.phase_eq Cut.form Cut.herm,
    WeylConstruction.phase_eq Cut.form Cut.herm,add_comm u w]
  change exp (-I * (⟪u,w⟫_ℂ).im) • _ = exp (-I * (⟪w,u⟫_ℂ).im) • _
  rw [h,k]

def opposite (C : Cut) (l : ℝ) (v : One) : State C.space :=
  ⟨C.coherent ((shifted C l).T (star v)),C.coherent_norm _⟩

theorem opposite_same (C : Cut) (B : Region) (m : ℝ)
    {t l : ℝ} (hl : l ≤ 0) (ht : l ≤ t) {v : One} (hv : v ∈ base) :
    Same ((B.split C m).left t).commutant (C.coherent 0) (opposite C l v).val := by
  let w := (shifted C l).T (star v)
  have k : C.W w ∈ (B.split C m).left t :=
    (B.geometric C m t _).mpr fun u hu =>
      commute_real C (reflected_real hv _ (later B C hl ht hu))
  have q : C.W w (C.coherent 0) = (opposite C l v).val := by
    rw [C.W_apply,inner_zero_right,zero_im,ofReal_zero,mul_zero,exp_zero,one_smul,add_zero]
    rfl
  intro T hT
  have a := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hT _ k) (C.coherent 0)
  change C.W w (T (C.coherent 0)) = T (C.W w (C.coherent 0)) at a
  rw [q] at a
  rw [← a]
  exact ((C.weyl_exists w).choose.norm_map _).symm

theorem real_nonzero : ∃ v : One, v ∈ base ∧ v ≠ 0 := by
  refine ⟨tensor (ray 0 0) (transverse 0 0),ray_mem _ _ _,fun h => ?_⟩
  have j : ∀ᵐ p : ℝ × Plane ∂(volume.prod volume), ray 0 0 p.1 * transverse 0 0 p.2 = 0 := by
    filter_upwards [tensor_ae (ray 0 0) (transverse 0 0),Lp.coeFn_zero ℂ 2
      (volume : Measure (ℝ × Plane))] with p k e
    rw [← k,h,e]
    rfl
  obtain ⟨s,hs,g⟩ := ((Measure.ae_ae_of_ae_prod j).and (ray_ae 0 0)).exists
  have a : ∀ᵐ y, y ∉ window 0 0 := by
    filter_upwards [hs,transverse_ae 0 0] with y hy e
    intro k
    rw [g,e,indicator_of_mem k] at hy
    exact (mul_ne_zero (exp_ne_zero _)
      (inv_ne_zero (ofReal_ne_zero.mpr (area_pos 0).ne'))) hy
  have b : volume (window 0 0) = 0 := by simpa using ae_iff.mp a
  have e := window_area 0 0
  rw [Measure.real,b,ENNReal.toReal_zero] at e
  exact (area_pos 0).ne e

theorem opposite_overlap (C : Cut) (l : ℝ) {v : One} (h : v ≠ 0) :
    ‖⟪C.coherent 0,(opposite C l v).val⟫_ℂ‖ < 1 := by
  change ‖⟪C.coherent 0,C.coherent ((shifted C l).T (star v))⟫_ℂ‖ < 1
  rw [C.coherent_inner,inner_zero_left,inner_zero_left,zero_add,add_zero,
    inner_self_eq_norm_sq_to_K,norm_exp,LinearIsometryEquiv.norm_map,star_norm]
  have e : -(‖v‖:ℂ)^2 / 2 = (↑(-(‖v‖^2)/2:ℝ) : ℂ) := by push_cast <;> rfl
  change Real.exp ((-(‖v‖:ℂ)^2 / 2).re) < 1
  rw [e,ofReal_re,Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr h))) two_pos

end
end FromAxioms.NullStress
