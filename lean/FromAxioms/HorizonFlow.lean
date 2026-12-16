import FromAxioms.RegularHorizon

/-!
# Constructing cut coordinates from a smooth generator flow

Work in local coordinates on the three-dimensional regular part of the
null hypersurface, centered on one generator. All maps are germs. Each
finite affine flow has a smooth local inverse and transports its own
velocity. The latter fact is derived from the composition law.
The null metric is represented by two orthonormal screen readings with
radical exactly the generator line. Only the initial cut is calibrated.
-/
namespace FromAxioms.HorizonCuts
open Matrix Set Filter Topology
noncomputable section

abbrev Tangent := ℝ × Transverse

structure SmoothFlow where
  p : Tangent
  move : ℝ × Tangent → Tangent
  D : ℝ → (ℝ × Tangent) →L[ℝ] Tangent
  diff : ∀ t, 0 ≤ t → HasFDerivAt move (D t) (t,p)
  zero : ∀ᶠ q in 𝓝 p, move (0,q) = q
  shift : ∀ t, 0 ≤ t → ∀ᶠ s in 𝓝 (0:ℝ), move (t,move (s,p)) = move (s+t,p)
  back : ∀ t, 0 ≤ t → ∃ b : Tangent → Tangent, DifferentiableAt ℝ b (move (t,p)) ∧
    ∀ᶠ q in 𝓝 p, b (move (t,q)) = q
  cut : Transverse → Tangent
  origin : cut 0 = p
  C : Transverse →L[ℝ] Tangent
  cut_diff : HasFDerivAt cut C 0
  read : ℝ → Tangent →L[ℝ] Transverse
  radical : ∀ t, 0 ≤ t → ∀ v, read t v = 0 ↔ ∃ a : ℝ, v = a • D t (1,0)
  calibrated : ∀ w, read 0 (C w) = w

namespace SmoothFlow
variable (F : SmoothFlow) {t : ℝ}

def A (t : ℝ) := (F.D t).comp (ContinuousLinearMap.inr ℝ ℝ Tangent)
def k (t : ℝ) := F.D t (1,0)

theorem move_diff (ht : 0 ≤ t) : HasFDerivAt (fun q => F.move (t,q)) (F.A t) F.p :=
  (F.diff t ht).comp (f:=fun q => (t,q)) F.p ((hasFDerivAt_const t F.p).prodMk (hasFDerivAt_id (𝕜:=ℝ) F.p))

theorem orbit_diff (ht : 0 ≤ t) :
    HasDerivAt (fun s => F.move (s,F.p)) (F.k t) t :=
  ((F.diff t ht).comp (f:=fun s => (s,F.p)) t ((hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const F.p t))).hasDerivAt

theorem injective (ht : 0 ≤ t) : Function.Injective (F.A t) := by
  obtain ⟨b,hb,inv⟩ := F.back t ht
  have e := ((hb.hasFDerivAt.comp F.p (F.move_diff ht)).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 F.p] b ∘ (fun q => F.move (t,q)) from inv.mono fun _ h => h.symm)).unique
      (hasFDerivAt_id (𝕜:=ℝ) F.p)
  have left (v : Tangent) : fderiv ℝ b (F.move (t,F.p)) (F.A t v) = v :=
    DFunLike.congr_fun e v
  exact Function.LeftInverse.injective left

theorem transport (ht : 0 ≤ t) : F.A t (F.k 0) = F.k t := by
  have h := F.move_diff ht
  have e : F.move (0,F.p) = F.p := F.zero.self_of_nhds
  have hm : HasFDerivAt (fun q => F.move (t,q)) (F.A t) (F.move (0,F.p)) := by rwa [e]
  have a := hm.comp_hasDerivAt 0 (F.orbit_diff le_rfl)
  have b := (show HasDerivAt (fun s => F.move (s,F.p)) (F.k t) (0+t) by
    rw [zero_add]; exact F.orbit_diff ht).comp_add_const 0 t
  exact a.unique (b.congr_of_eventuallyEq (F.shift t ht))

def J (t : ℝ) : Screen :=
  LinearMap.toMatrix' (((F.read t).comp ((F.A t).comp F.C)).toLinearMap)

theorem apply_J (t : ℝ) (w : Transverse) : F.J t *ᵥ w = F.read t (F.A t (F.C w)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem initial : F.J 0 = 1 := by
  have h : F.A 0 = ContinuousLinearMap.id ℝ Tangent :=
    ((F.move_diff le_rfl).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 F.p] _ from F.zero.mono fun _ h => h.symm)).unique (hasFDerivAt_id (𝕜:=ℝ) _)
  apply Matrix.mulVec_injective
  funext w
  rw [F.apply_J,h,one_mulVec]
  exact F.calibrated w

theorem nonsingular (ht : 0 ≤ t) : (F.J t).det ≠ 0 := by
  intro bad
  obtain ⟨w,hw,h⟩ := exists_mulVec_eq_zero_iff.mpr bad
  rw [F.apply_J] at h
  obtain ⟨a,ha⟩ := (F.radical t ht _).mp h
  have e : F.C w = a • F.k 0 := F.injective ht (by rw [map_smul,F.transport ht]; exact ha)
  exact hw ((F.calibrated w).symm.trans ((F.radical 0 le_rfl _).mpr ⟨a,e⟩))
end SmoothFlow
end
end FromAxioms.HorizonCuts
