import math.BilocalLadder
import math.WordPowers

/-!
# Finite Hermitian combinations of bilocal fields

The two legs may refer to different, nonorthogonal modes and the
coefficient of each creation is arbitrary complex. The annihilation
coefficient is its complex conjugate.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies WordOperators CyclicIsometry
open scoped InnerProductSpace ComplexConjugate

variable {H I K E Λ : Type} [Fintype Λ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x : I → H} {t : ℂ} {f : Prep I → K} {g : Prep I → E}
  (z : Λ → Fin 2 → I) (a : Λ → ℂ)

def insertions (t : ℂ) (x : I → H) (f : Prep I → K) (p : Prep I) : K :=
  ∑ i, (a i • create (z i) f p + conj (a i) • annihilate t x (z i) f p)

def field (t : ℂ) (x : I → H) (f : Prep I → K) := operator f (insertions z a t x f)

theorem pair (v : Realizes t x f) : tested f (insertions z a t x f) (insertions z a t x f) := by
  intro p q
  rw [insertions,insertions,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,starRingEnd_self_apply]
  rw [test (z i) v p q,reverse (test (z i) v) p q,add_comm]

theorem invariant (t : ℂ) (x : I → H) (f : Prep I → K) (p : Prep I) :
    insertions z a t x f p ∈ core f :=
  (core f).sum_mem fun i _ => (core f).add_mem
    ((core f).smul_mem _ (Submodule.subset_span ⟨⟨p.1+1,prepend (z i) p.2⟩,rfl⟩))
    ((core f).smul_mem _ (in_span _ _ _ _))

theorem symmetric (d : Total f) (v : Realizes t x f) :
    SymmetricCore f (insertions z a t x f) :=
  ⟨d,pair z a v,invariant z a t x f⟩

theorem map (L : K →ₗ[ℂ] E) (e : ∀ p, L (f p) = g p) (t : ℂ) (x : I → H) (p : Prep I) :
    L (insertions z a t x f p) = insertions z a t x g p := by
  have h (w : Fin 2 → I) : L (annihilate t x w f p) = annihilate t x w g p := by
    obtain ⟨(_|k),p⟩ := p
    · simp [annihilate]
    simp only [annihilate,erasePair,map_sum,map_add,map_smul,e]
  simp only [insertions,map_sum,map_add,map_smul,h,create,e]

theorem lifted (d : Total f) (v : Realizes t x f) (p : Prep I) :
    (symmetric z a d v).action (input f p) = insertions z a t x (input f) p := by
  apply Subtype.ext
  refine ((symmetric z a d v).marked p).trans ?_
  exact (map z a (core f).subtype (f := input f) (g := f) (fun _ => rfl) t x p).symm

end
end Theory.QuadraticWords
