import math.ModelOperations

/-!
# Inverses in compact semigroups of surjections

A compact set of operators closed under multiplication contains a
two-sided inverse for each element if its only idempotent is the identity.
Surjectivity on a spanning state set gives this idempotent condition.
In finite dimensions a closed family of maps preserving a compact
spanning set is automatically compact.
-/
namespace Theory.CompactDevices
open Set ModelOperations
noncomputable section

theorem inverse_in_compact {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] (S : Submonoid M) (hc : IsCompact (S : Set M))
    (unique : ∀ p ∈ S, p * p = p → p = 1) {f : M} (hf : f ∈ S) :
    ∃ g ∈ S, f * g = 1 ∧ g * f = 1 := by
  let K := (fun g => f * g) '' (S : Set M)
  have closed : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a * (f * b), S.mul_mem ha (S.mul_mem hf hb), (mul_assoc _ _ _).symm⟩
  obtain ⟨_, ⟨g,hg,rfl⟩, he⟩ := exists_idempotent_in_compact_subsemigroup
    (fun r : M => continuous_id.mul continuous_const) K
    ⟨f*1,1,S.one_mem,rfl⟩ (hc.image (continuous_const.mul continuous_id)) closed
  have left := unique _ (S.mul_mem hf hg) he
  refine ⟨g,hg,left,unique _ (S.mul_mem hg hf) ?_⟩
  rw [mul_assoc,← mul_assoc f,left,one_mul]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

theorem idempotent (sp : Submodule.span ℝ O.states = ⊤)
    {p : Module.End ℝ V} (hp : p ∈ O.changes) (h : p * p = p) : p = 1 := by
  apply LinearMap.ext_on sp
  intro x hx
  obtain ⟨y,_,rfl⟩ := (O.onto p hp).symm.subset hx
  exact DFunLike.congr_fun h y

/-- A faithful compact realization is sufficient, without a topology
on the set of names of devices. -/
theorem inverse_of_realization {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] (ρ : Module.End ℝ V →* M) (inj : Function.Injective ρ)
    (sp : Submodule.span ℝ O.states = ⊤)
    (hc : IsCompact (ρ '' (O.changes : Set (Module.End ℝ V)))) :
    ∀ f ∈ O.changes, ∃ g ∈ O.changes, f * g = 1 ∧ g * f = 1 := by
  intro f hf
  have idem : ∀ p ∈ O.changes.map ρ, p * p = p → p = 1 := by
    rintro _ ⟨p,hp,rfl⟩ h
    rw [← map_mul] at h
    rw [idempotent O sp hp (inj h),map_one]
  obtain ⟨_,⟨g,hg,rfl⟩,l,r⟩ := inverse_in_compact (O.changes.map ρ) hc idem
    (show ρ f ∈ O.changes.map ρ from ⟨f,hf,rfl⟩)
  exact ⟨g,hg,inj (by rw [map_mul,l,map_one]),inj (by rw [map_mul,r,map_one])⟩

section Coordinates
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def realization : Module.End ℝ W →* (W →L[ℝ] W) where
  toFun f := LinearMap.toContinuousLinearMap f
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

theorem faithful : Function.Injective (realization (W := W)) :=
  LinearMap.toContinuousLinearMap.injective

theorem compact_of_closed {K : Set W} (compact : IsCompact K)
    (sp : Submodule.span ℝ K = ⊤)
    {S : Set (W →L[ℝ] W)} (closed : IsClosed S)
    (stable : ∀ f ∈ S, MapsTo f K K) : IsCompact S := by
  classical
  obtain ⟨v,hv,sv,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ K
  let b := Module.Basis.mk ind (show ⊤ ≤ Submodule.span ℝ (range v) by rw [sv,sp])
  let ι := Fin (Module.finrank ℝ (Submodule.span ℝ K))
  let chart : (ι → W) ≃ₗ[ℝ] (W →L[ℝ] W) :=
    (b.constr ℝ).trans LinearMap.toContinuousLinearMap
  have ck : IsCompact (univ.pi (fun _ : ι => K)) := isCompact_univ_pi fun _ => compact
  apply (ck.image chart.toLinearMap.continuous_of_finiteDimensional).of_isClosed_subset closed
  intro f hf
  refine ⟨fun i => f (b i),fun i _ => stable f hf (by simpa [b] using hv i),?_⟩
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.ext_on (show Submodule.span ℝ (range b) = ⊤ from b.span_eq)
  rintro _ ⟨i,rfl⟩
  exact b.constr_basis ℝ (fun i => f (b i)) i

theorem inverse_of_closed (D : Operations W) (compact : IsCompact D.states)
    (sp : Submodule.span ℝ D.states = ⊤)
    (closed : IsClosed (realization '' (D.changes : Set (Module.End ℝ W)))) :
    ∀ f ∈ D.changes, ∃ g ∈ D.changes, f * g = 1 ∧ g * f = 1 := by
  apply inverse_of_realization D realization faithful sp
  apply compact_of_closed compact sp closed
  rintro _ ⟨g,hg,rfl⟩
  exact moves D hg

end Coordinates
end
end Theory.CompactDevices
