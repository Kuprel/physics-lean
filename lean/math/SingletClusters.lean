import math.BosonFibres
import math.ColourSupport
import math.SingletPackets

/-!
# Two descriptions of arbitrary products of quadratic singlets

Each vertex has two legs with the same colour. The packets on the legs
may be different, so the construction includes bilocal singlets.
One description uses the coloured Fock space. The other uses tensors
of uncoloured boson packets, one packet for each nonempty cluster.
Neither the cluster vectors nor their ambient Hilbert space depend on D.
-/
namespace Theory.SingletClusters
noncomputable section
set_option autoImplicit false
open BosonPermanent ColourSupport
open SingletPackets (colour colour_inner Coloured)
open scoped InnerProductSpace ComplexConjugate Classical

abbrev Legs (A : Type) := A × Fin 2

variable {A B H : Type} {r s D : ℕ}

def tag (a : A → Fin r) (i : Legs A) := a i.1

variable [Fintype A] [Fintype B]

theorem same_support (a : A → Fin r) (b : B → Fin r) (e : Legs A ≃ Legs B)
    (he : ∀ i, tag a i = tag b (e i)) : used a = used b := by
  ext c
  rw [ColourSupport.mem,ColourSupport.mem]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(e (i,0)).1,(he (i,0)).symm⟩
  rintro ⟨j,rfl⟩
  refine ⟨(e.symm (j,0)).1,?_⟩
  simpa only [tag,Equiv.apply_symm_apply] using he (e.symm (j,0))

variable [DecidableEq A] [DecidableEq B]

def term (g : Legs A → Legs B → ℂ) (r : ℕ) (a : A → Fin r) (b : B → Fin r) :=
  contractions (fun i j => if tag a i = tag b j then g i j else 0)

theorem incompatible (g : Legs A → Legs B → ℂ) (a : A → Fin r) (b : B → Fin r)
    (h : used a ≠ used b) : term g r a b = 0 := by
  apply Fintype.sum_eq_zero
  intro e
  have bad : ¬∀ i, tag a i = tag b (e i) := fun he => h (same_support a b e he)
  obtain ⟨i,hi⟩ := not_forall.mp bad
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem relabel (g : Legs A → Legs B → ℂ) (e : Fin r → Fin D) (h : Function.Injective e)
    (a : A → Fin r) (b : B → Fin r) : term g D (e ∘ a) (e ∘ b) = term g r a b := by
  unfold term
  congr 1
  funext i j
  by_cases b' : a i.1 = b j.1 <;> simp [tag,h.eq_iff,b']

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- One choice of the boundary colour on each singlet. -/
def component (x : Legs A → H) (a : A → Fin D) : Fock (Coloured D H) :=
  packet (fun i => colour (tag a i) (x i))

def group (x : Legs A → H) (a : A → Fin r) (c : Fin r) : Fock H :=
  packet (fun i : {i // tag a i = c} => x i.val)

/-- All packets belonging to one cluster are symmetrized together. -/
def clusters (x : Legs A → H) (a : A → Fin r) : Fock (Fock H) :=
  ordered (group x a)

def layer (x : Legs A → H) (r : ℕ) : Fock (Fock H) :=
  ∑ a : Onto A r, clusters x a.val

def raw (D : ℕ) (x : Legs A → H) : Fock (Coloured D H) :=
  ∑ a : A → Fin D, component x a

def propagator (x : Legs A → H) (y : Legs B → H) (i : Legs A) (j : Legs B) := ⟪x i,y j⟫_ℂ

theorem component_inner (x : Legs A → H) (y : Legs B → H) (a : A → Fin D) (b : B → Fin D) :
    ⟪component x a,component y b⟫_ℂ = term (propagator x y) D a b := by
  simp only [component,packet_inner,colour_inner,term,propagator]

theorem clusters_inner (x : Legs A → H) (y : Legs B → H) (a : A → Fin r) (b : B → Fin r) :
    ⟪clusters x a,clusters y b⟫_ℂ = term (propagator x y) r a b := by
  rw [clusters,clusters,ordered_inner]
  exact (species (tag a) (tag b) x y).symm

theorem layer_inner (x : Legs A → H) (y : Legs B → H) (r : ℕ) :
    ⟪layer x r,layer y r⟫_ℂ = ontoSum (term (propagator x y)) r := by
  rw [layer,layer,sum_inner]
  simp only [inner_sum,clusters_inner,ontoSum]

theorem orthogonal (x : Legs A → H) (y : Legs B → H) (h : r ≠ s) :
    ⟪layer x r,layer y s⟫_ℂ = 0 := by
  have e (a : Onto A r) (b : Onto B s) :
      ⟪clusters x a.val,clusters y b.val⟫_ℂ = 0 :=
    different_lengths (by simp [h])
  simp only [layer,sum_inner,inner_sum,e,Finset.sum_const_zero]

/-- The coefficient of each binomial polynomial in the unnormalized
Gram matrix is itself the Gram matrix of a rank-independent family. -/
theorem expansion (D : ℕ) (x : Legs A → H) (y : Legs B → H) :
    ⟪raw D x,raw D y⟫_ℂ =
      ∑ r ∈ Finset.range (D+1), (D.choose r:ℂ)*⟪layer x r,layer y r⟫_ℂ := by
  rw [raw,raw,sum_inner]
  simp only [inner_sum,component_inner,layer_inner]
  exact count D (term (propagator x y)) (incompatible _) (fun _ => relabel _)

end
end Theory.SingletClusters
