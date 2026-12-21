import math.WordOperators

/-!
# Transporting the graph and its closure

A unitary that matches the specified input and output on the labels
conjugates the operators on their spans. It also transports their
closures, including the domains.
-/
namespace Theory.WordOperators
noncomputable section
set_option autoImplicit false
open Submodule CyclicIsometry HamiltonianDictionary
open scoped InnerProductSpace

variable {I H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {f g h : I → H} {a b c : I → K} {T : H ≃ₗᵢ[ℂ] K}

theorem sends (x : ∀ i, T (f i) = a i) (y : ∀ i, T (g i) = b i)
    {z : H × H} (e : z ∈ pairs f g) : (T z.1,T z.2) ∈ pairs a b := by
  induction e using Submodule.span_induction with
  | mem z e =>
    obtain ⟨i,rfl⟩ := e
    exact (show (T (f i),T (g i)) ∈ pairs a b by rw [x,y]; exact label a b i)
  | zero => simp; exact (pairs a b).zero_mem
  | add _ _ _ _ p q =>
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact add_mem p q
  | smul _ _ _ p =>
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul]
    exact smul_mem _ _ p

theorem transport (s : Total f) (t : Total a) (p : tested f g h) (q : tested a b c)
    (x : ∀ i, T (f i) = a i) (y : ∀ i, T (g i) = b i) :
    Conjugates (operator f g) (operator a b) T := by
  intro u v
  rw [graph s p,graph t q]
  refine ⟨fun m => sends x y m,fun m => ?_⟩
  have r := sends (T := T.symm) (a := f) (b := g)
    (fun i => by rw [← x,T.symm_apply_apply]) (fun i => by rw [← y,T.symm_apply_apply]) m
  simpa using r

variable {A : H →ₗ.[ℂ] H} {B : K →ₗ.[ℂ] K}

theorem inverse (p : Conjugates A B T) : Conjugates B A T.symm := by
  intro x y
  simpa using (p (T.symm x) (T.symm y)).symm

theorem sends_closure (p : Conjugates A B T) (r : A.IsClosable) (s : B.IsClosable)
    (x y : H) (e : (x,y) ∈ A.closure.graph) : (T x,T y) ∈ B.closure.graph := by
  rw [← r.graph_closure_eq_closure_graph] at e
  have z : IsClosed {u : H × H | (T u.1,T u.2) ∈ B.closure.graph} :=
    s.closure_isClosed.preimage (T.continuous.comp continuous_fst |>.prodMk
      (T.continuous.comp continuous_snd))
  apply closure_minimal _ z e
  intro u d
  exact LinearPMap.le_graph_of_le (LinearPMap.le_closure B) ((p u.1 u.2).mp d)

theorem closures (p : Conjugates A B T) (r : A.IsClosable) (s : B.IsClosable) :
    Conjugates A.closure B.closure T := by
  intro x y
  exact ⟨sends_closure p r s x y,fun e => by
    simpa using sends_closure (inverse p) s r (T x) (T y) e⟩

end
end Theory.WordOperators
