import FromAxioms.PacketPowers

/-!
# The support of the relative modular powers

The closed commutant orbit of an arbitrary vector is the support of
the complementary resolvent. Spectral packets are dense there, even
when the vector is neither cyclic nor separating.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

def orbitRange (M : VonNeumannAlgebra H) (b : H) : Submodule ℂ H where
  carrier := {x | ∃ Y ∈ M.commutant, Y b = x}
  zero_mem' := ⟨0,zero_mem _,rfl⟩
  add_mem' := by
    rintro _ _ ⟨T,hT,rfl⟩ ⟨S,hS,rfl⟩
    exact ⟨T+S,add_mem hT hS,rfl⟩
  smul_mem' := by
    rintro w _ ⟨T,hT,rfl⟩
    exact ⟨w • T,M.commutant.toStarSubalgebra.toSubalgebra.toSubmodule.smul_mem w hT,rfl⟩

def orbitSpace (M : VonNeumannAlgebra H) (b : H) := (orbitRange M b).topologicalClosure

theorem orbit_closed (M : VonNeumannAlgebra H) (b : H) :
    IsClosed (orbitSpace M b : Set H) := isClosed_topologicalClosure _

theorem orbit_mem (b : H) (hy : Y ∈ M.commutant) :
    Y b ∈ orbitSpace M b :=
  (orbitRange M b).le_topologicalClosure ⟨Y,hy,rfl⟩

theorem self_mem (M : VonNeumannAlgebra H) (b : H) : b ∈ orbitSpace M b :=
  orbit_mem b (Y:=1) (one_mem _)

theorem orbit_induct (h : x ∈ orbitSpace M b) {P : H → Prop} (cl : IsClosed {y | P y})
    (g : ∀ Y ∈ M.commutant, P (Y b)) : P x := by
  have e : (orbitSpace M b : Set H) ⊆ {y | P y} := by
    apply closure_minimal _ cl
    rintro _ ⟨Y,hY,rfl⟩
    exact g Y hY
  exact e h

theorem orbit_invariant (hy : Y ∈ M.commutant) (h : x ∈ orbitSpace M b) :
    Y x ∈ orbitSpace M b := by
  refine orbit_induct h (P:=fun z => Y z ∈ orbitSpace M b)
    ((orbit_closed M b).preimage Y.continuous) ?_
  intro Z hz
  exact orbit_mem b (Y:=Y*Z) (mul_mem hy hz)

theorem opposite_mem (ha : Standard M a) (b x : H) :
    (1-C M a b) x ∈ orbitSpace M b := by
  rw [← C_opposite ha]
  refine (first_link M.commutant b a x).induction (P:=fun u _ => u ∈ orbitSpace M b)
    ((orbit_closed M b).preimage (continuous_fst.comp flat.continuous)) ?_
  exact fun _ h => orbit_mem b h

theorem orbit_le (ha : Standard M a) (b : H) :
    orbitSpace M b ≤ (LinearMap.range (1-C M a b).toLinearMap).topologicalClosure := by
  let K := LinearMap.range (1-C M a b).toLinearMap
  rw [← orthogonal_orthogonal_eq_closure]
  intro x hx
  refine (Kᗮ.mem_orthogonal x).mpr fun y hy => ?_
  have e : ⟪(1-C M a b) y,y⟫_ℂ = 0 := (K.mem_orthogonal _).mp hy _ ⟨y,rfl⟩
  rw [← C_opposite ha] at e
  have q := compression_sq M.commutant.toStarSubalgebra b a y
  rw [show compression M.commutant.toStarSubalgebra b a = C M.commutant b a from rfl,e,
    Complex.zero_re,eq_comm,sq_eq_zero_iff,norm_eq_zero] at q
  have k : C M.commutant b a y = 0 := by
    unfold C
    change ((graph M.commutant.toStarSubalgebra b a).starProjection (vec y 0)).ofLp.1 = 0
    rw [q]
    rfl
  rw [C_opposite ha,sub_apply,one_apply_eq_self,sub_eq_zero] at k
  have p := first_link M a b y
  have s := second_link ha b y
  rw [← k] at p s
  rw [sub_self] at s
  have j := p.adjoint s
  rw [inner_zero_left,inner_self_eq_zero] at j
  rw [j] at p
  refine orbit_induct hx (P:=fun z => ⟪y,z⟫_ℂ = 0)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ?_
  intro Y hY
  have t := p.adjoint (link a b (M:=M.commutant) (B:=star Y) (star_mem hY))
  rw [inner_zero_left,star_star] at t
  rw [← inner_conj_symm,← t,map_zero]

theorem packets_on (ha : Standard M a) (hx : x ∈ orbitSpace M b) :
    x ∈ closure {z | Nonempty (Packet M a b z)} := by
  let D := (1 : H →L[ℂ] H) - C M a b
  have k : Set.range D ⊆ closure {z | Nonempty (Packet M a b z)} := by
    rintro _ ⟨z,rfl⟩
    have h : Set.range (C M a b) ⊆ D ⁻¹' closure {w | Nonempty (Packet M a b w)} := by
      rintro _ ⟨w,rfl⟩
      change D (C M a b w) ∈ closure {u | Nonempty (Packet M a b u)}
      have e : D (C M a b w) = C M a b (D w) := by
        simp only [D,sub_apply,one_apply_eq_self,map_sub]
      rw [e]
      exact packet_product M a b w
    exact closure_minimal h (isClosed_closure.preimage D.continuous) (dense_C ha b z)
  exact closure_minimal k isClosed_closure (orbit_le ha b hx)

theorem flow_mem (ha : Standard M a) (hx : x ∈ orbitSpace M b) (t : ℝ) :
    (flow M a b).U t x ∈ orbitSpace M b := by
  refine closure_minimal (t:=((flow M a b).U t) ⁻¹' (orbitSpace M b : Set H)) ?_
    ((orbit_closed M b).preimage ((flow M a b).U t).continuous) (packets_on ha hx)
  rintro y ⟨p⟩
  change (flow M a b).U t y ∈ orbitSpace M b
  rw [← p.time]
  have e := p.next (axis t-1)
  rw [sub_add_cancel] at e
  have h := opposite_mem ha b (p.atTime (axis t-1)+p.atTime (axis t))
  rwa [sub_apply,one_apply_eq_self,e,add_sub_cancel_left] at h

end
end FromAxioms.RelativeGraph.Resolvent
