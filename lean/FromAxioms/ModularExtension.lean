import FromAxioms.OrbitComplement
import FromAxioms.ModularVector
import FromAxioms.LocalModularActions

/-!
# Unitary extensions and the two commuting actions

A local partial isometry from the support of b moves that support
by the vacuum modular group. Apply the same argument to the
complementary vector to fill the orthogonal complement.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

open CutEntropy

theorem inverse_mem (ha : Standard M a) (hx : x ∈ orbitSpace M b) (s : ℝ) :
    ((flow M a b).U s).symm x ∈ orbitSpace M b := by
  have h : ((flow M a b).U s).symm x = (flow M a b).U (-s) x := by
    rw [LinearIsometryEquiv.symm_apply_eq,← Stone.Flow.add,add_neg_cancel,Stone.Flow.zero]
  rw [h]
  exact flow_mem ha hx _

theorem extend_change (ha : Standard M a) (b : H) (t : ℝ) :
    ∃ U : UnitaryOp H, actsIn U M ∧ ∀ x ∈ orbitSpace M b, U x = change M a b a t x := by
  obtain ⟨d,hd⟩ := complement_vector ha b
  have v (x) (hx : x ∈ (orbitSpace M b)ᗮ) :
      (flow M a d).U (-t) x ∈ (orbitSpace M b)ᗮ := by
    rw [← hd] at hx ⊢
    exact flow_mem ha hx _
  have w (x) (hx : x ∈ (orbitSpace M b)ᗮ) :
      ((flow M a d).U (-t)).symm x ∈ (orbitSpace M b)ᗮ := by
    rw [← hd] at hx ⊢
    exact inverse_mem ha hx _
  obtain ⟨F,h,k⟩ := glue_unitaries (orbitSpace M b) (orbit_closed _ _)
    ((flow M a b).U (-t)) ((flow M a d).U (-t))
    (fun _ hx => flow_mem ha hx _) (fun _ hx => inverse_mem ha hx _) v w
  let U := F.trans ((flow M a a).U t)
  have p (x) (hx : x ∈ orbitSpace M b) : U x = change M a b a t x := by
    rw [action,show U x = (flow M a a).U t (F x) from rfl,h x hx]
  have q (x) (hx : x ∈ orbitSpace M d) : U x = change M a d a t x := by
    rw [hd] at hx
    rw [action,show U x = (flow M a a).U t (F x) from rfl,k x hx]
  refine ⟨U,?_,p⟩
  apply acts_of_commute
  intro Y hy x
  let K := orbitSpace M b
  let : CompleteSpace K := (orbit_closed M b).completeSpace_coe
  let : K.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace K
  have i : K.starProjection x ∈ orbitSpace M b := K.starProjection_apply_mem _
  have j : x-K.starProjection x ∈ orbitSpace M d := by
    rw [hd]
    exact sub_starProjection_mem_orthogonal (K:=K) _
  change Y (U x) = U (Y x)
  have eq (z) (hz : z ∈ orbitSpace M b) : Y (U z) = U (Y z) := by
    rw [p z hz,p _ (orbit_invariant hy hz),local_on ha ha t hy hz]
  have eq' (z) (hz : z ∈ orbitSpace M d) : Y (U z) = U (Y z) := by
    rw [q z hz,q _ (orbit_invariant hy hz),local_on ha ha t hy hz]
  have g := eq' _ j
  rwa [map_sub,map_sub,map_sub,map_sub,eq _ i,sub_left_inj] at g

/-- The vector x can have an arbitrary support in either algebra. -/
def all_actions {N : ℝ → VonNeumannAlgebra H} {A : Motion H} {t : ℝ}
    (ha : Standard (N t) a) (x : H)
    (vac : ∀ s, (flow (N t).commutant a a).U s = A.about t s) :
    LocalActions A N a x t where
  U s := (extend_change ha.swap x s).choose
  V s := (extend_change ha x (-s)).choose
  localU s := (extend_change ha.swap x s).choose_spec.1
  localV s := (extend_change ha x (-s)).choose_spec.1
  right s := by
    rw [(extend_change ha.swap x (-s)).choose_spec.2 _ (self_mem _ _),
      on_vector ha.swap ha.swap,VonNeumannAlgebra.commutant_commutant,neg_neg]
  left s := by
    rw [(extend_change ha x (-s)).choose_spec.2 _ (self_mem _ _),
      on_vector ha ha,neg_neg]
  product s := by
    rw [(extend_change ha x (-s)).choose_spec.2 _ (self_mem _ _),
      on_vector ha ha,neg_neg,
      (extend_change ha.swap x s).choose_spec.2 _ (flow_mem ha.swap (self_mem _ _) s),
      action,← Stone.Flow.add,neg_add_cancel,Stone.Flow.zero,vac]

end
end FromAxioms.RelativeGraph.Resolvent
