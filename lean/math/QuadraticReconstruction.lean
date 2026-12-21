import math.QuadraticReadout
import math.QuadraticScattering

/-!
# Recovering the dynamics from the word Gram matrix

Preparation matching intertwines creation by definition. Totality
and formal adjointness give the same statement for annihilation,
even for realizations in different one-particle spaces.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies CyclicDictionary CyclicIsometry Galerkin
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {H K H' E I Λ : Type} [Fintype Λ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}
  (m : Model t x f) (n : Model u x' g) {T : K ≃ₗᵢ[ℂ] E}
  (e : ∀ p, T (f p) = g p)

include m n in
theorem gram_words (w : t = u) (h : ∀ i j, ⟪x i,x j⟫_ℂ = ⟪x' i,x' j⟫_ℂ) :
    EqualWords f g := by
  rintro ⟨k,p⟩ ⟨l,q⟩
  by_cases a : k = l
  · subst l
    simp only [m.realizes.same,n.realizes.same,kernel,SingletLoops.series,SingletLoops.value,
      SingletClusters.propagator,Function.comp_apply,w,h]
  rw [m.realizes.distinct p q a,n.realizes.distinct p q a]

include m n e in
theorem read_removal (z : Fin 2 → I) (p : Prep I) :
    T (annihilate t x z f p) = annihilate u x' z g p := by
  apply sub_eq_zero.mp
  apply n.total
  intro q
  rw [inner_sub_right,← test _ n.realizes,← e q,← e p,show create z g q = T (create z f q) from (e _).symm,
    T.inner_map_map,T.inner_map_map,← test _ m.realizes,sub_self]

include m n e in
theorem read_insertion (z : Λ → Fin 2 → I) (a : Λ → ℂ) (p : Prep I) :
    T (insertions z a t x f p) = insertions z a u x' g p := by
  simp only [insertions,map_sum,map_add,map_smul,create,e,read_removal m n e]

variable [CompleteSpace K] [CompleteSpace E]

include m n in
theorem identification (a : EqualWords f g) :
    ∃ T : K ≃ₗᵢ[ℂ] E, ∀ p, T (f p) = g p := by
  obtain ⟨L,b⟩ := extension f g m.total a
  have onto : Function.Surjective L := by
    change Function.Surjective L.toLinearMap
    apply LinearMap.range_eq_top.mp
    exact full n.total L.isometry.isClosedEmbedding.isClosed_range (fun p => ⟨_,b p⟩)
  exact ⟨LinearIsometryEquiv.ofSurjective L onto,b⟩

variable [CompleteSpace H] [CompleteSpace H'] {α : Act I}
  (h : Stationary α x) (k : Stationary α x')

include e in
theorem driven_transport (J : Pulse I) (s r : ℝ) (y : K) :
    T (m.propagator (J.path h) s r y) = n.propagator (J.path k) s r (T y) := by
  let ψ := fun b => T (m.propagator (J.path h) s b y)
  have a : Weak (n.test (J.path k)) ψ := by
    apply (n.weak_iff _).mpr
    intro p v
    have w : T (insertions ((J.path h).legs v) ((J.path h).amplitude v) t x f p) =
        insertions ((J.path k).legs v) ((J.path k).amplitude v) u x' g p := read_insertion m n e _ _ _
    simp only [ψ,← w,← e,T.inner_map_map]
    exact m.trace (J.path h) s y p v
  have b : Bounded ψ := by
    refine ⟨‖y‖,norm_nonneg _,fun v => ?_⟩
    simp only [ψ,LinearIsometryEquiv.norm_map,le_refl]
  have i : ψ s = T y := congrArg T ((m.system (J.path h)).initial s y)
  exact congrFun ((n.system _).identify s a b i) r

include e in
theorem driven_equal (J : Pulse I) : m.response h J = n.response k J := by
  have a (y : K) : T (m.scatter h J y) = n.scatter k J (T y) :=
    driven_transport m n e h k J _ _ y
  rw [Model.response,Model.response,← T.inner_map_map,a,e]

theorem response_of_words (a : EqualWords f g) : ∀ J, m.response h J = n.response k J := by
  obtain ⟨_,b⟩ := identification m n a
  exact driven_equal m n b h k

end
end Theory.QuadraticWords
