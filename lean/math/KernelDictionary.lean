import math.KernelSector

/-!
# A spacetime patch fixes the plane, the Hamiltonian and the full source functional

Both sides are generic positive operator fields. The proof proceeds
from scalar amplitudes in an arbitrarily small patch. There is no
hypothesis matching ranks, spectra, point observables or ordered words.
-/
namespace Theory.Droplet.KernelSector
noncomputable section
set_option autoImplicit false
open CyclicDictionary SpatialSource HamiltonianDictionary Set Filter Topology
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : ℂ → H →L[ℂ] H} {B : ℂ → K →L[ℂ] K} {F : Stone.Flow H} {G : Stone.Flow K}
    {v : H} {w : K} {U : H ≃ₗᵢ[ℂ] K} {D : Set Place} {S : Set (ℝ × Place)}
    (h : KernelSector F A v) (k : KernelSector G B w)
include h k

theorem plane_map {p : Place}
    (e : ∀ᶠ q in 𝓝 p, ∀ x, U (upper A q x) = upper B q (U x))
    (z : ℂ) (x : H) : U (A z x) = B z (U x) := by
  let f (u : ℂ) := U (A u x)
  let g (u : ℂ) := B u (U x)
  have a : Continuous f := U.continuous.comp (h.cont.clm_apply continuous_const)
  have b : Continuous g := k.cont.clm_apply continuous_const
  have c (u : ℂ) : ‖f u‖ ≤ ‖x‖ := by
    unfold f
    rw [U.norm_map]
    exact ((A u).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (h.norm _))
  have d (u : ℂ) : ‖g u‖ ≤ ‖U x‖ :=
    ((B u).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (k.norm _))
  suffices upper f =ᶠ[𝓝 p] upper g from congrFun (recover_patch a b c d this) z
  filter_upwards [e] with q hq
  have m := hq x
  rw [upper,upper, extend_apply h.cont h.norm _ (Real.exp_pos _),
    extend_apply k.cont k.norm _ (Real.exp_pos _)] at m
  refine Eq.trans ?_ m
  unfold upper extend f
  change _ = U.toLinearIsometry _
  symm
  rw [← Complex.coe_smul, map_smul, ← LinearIsometry.integral_comp_comm]
  simp only [← Complex.coe_smul, map_smul, LinearIsometryEquiv.coe_toLinearIsometry]

theorem global_map (m : ∀ z x, U (A z x) = B z (U x)) (q : Place) (x : H) :
    U (upper A q x) = upper B q (U x) :=
  extend_map h.cont h.norm k.cont k.norm U m _ (Real.exp_pos _) x

theorem from_patch (hs : IsOpen S) (hne : S.Nonempty)
    (e : Weak S (functional F (upper A) v) (functional G (upper B) w)) :
    ∃! U : H ≃ₗᵢ[ℂ] K, U v = w ∧ (∀ t x, U (F.U t x) = G.U t (U x)) ∧
      (∀ z x, U (A z x) = B z (U x)) := by
  obtain ⟨⟨t,p⟩,hp⟩ := hne
  obtain ⟨T,hT,V,hV,sub⟩ := mem_nhds_prod_iff.mp (hs.mem_nhds hp)
  obtain ⟨a,b,⟨ha,hb⟩,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  let D := interior V
  have hd : D ∈ 𝓝 p := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)
  have he : Weak (Ioo a b ×ˢ D) (functional F (upper A) v) (functional G (upper B) w) :=
    fun g hg hk hsub => e g hg hk (hsub.trans ((Set.prod_mono ht interior_subset).trans sub))
  have patch := he.reconstruct (h.patch hd) (k.patch hd)
    (fun i => isOpen_interior.mem_nhds i.property) (ha.trans hb)
  obtain ⟨U,q,unique⟩ := patch
  refine ⟨U,⟨q.1,fun s => q.2 (.inl s), h.plane_map k (p := p) ?_⟩, ?_⟩
  · exact eventually_of_mem hd fun r hr => q.2 (.inr ⟨r,hr⟩)
  · rintro L ⟨hv,ht,hm⟩
    apply unique L
    refine ⟨hv,?_⟩
    rintro (s|i)
    · exact ht s
    · exact h.global_map k hm i.val

theorem local_iff (hs : IsOpen S) (hne : S.Nonempty) :
    Weak S (functional F (upper A) v) (functional G (upper B) w) ↔
      Duality v w (action F) (action G) (observe (upper A) id) (observe (upper B) id)
        (functional F (upper A) v) (functional G (upper B) w) := by
  constructor
  · intro e
    obtain ⟨U,⟨hv,ht,hm⟩,_⟩ := h.from_patch k hs hne e
    have m := h.global_map k hm
    refine ⟨U,hv,ht,m,fun J => ?_⟩
    exact (functional_map J (upper_cont h.cont h.norm) (upper_cont k.cont k.norm) U ht m v).trans
      (by rw [hv])
  · rintro ⟨_,_,_,_,e⟩ _ _ _ _
    exact (Eventually.of_forall fun _ => e _).frequently

end
end Theory.Droplet.KernelSector
