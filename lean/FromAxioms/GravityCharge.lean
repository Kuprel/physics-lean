import FromAxioms.CovariantDensity

/-!
# From a diffeomorphism current to a surface charge

The second derivatives of ξ in the current come entirely from the
connection. Move one derivative onto the curvature momentum. The remainder
is a conserved first-order current, so the local potential lemma supplies
the rest of the charge. That term drops out on a bifurcation surface.
-/

namespace FromAxioms.GravityCharge
noncomputable section
open NoetherPotential CovariantDensity
variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]
  (D : Chart n A) (T : Theory n ι A)

def principal (ξ : Vec n A) (a b : Fin n) :=
  ∑ i, ∑ j, T.conn.grad a (b,i,j) * D.d j (ξ i)

omit [Fintype ι] in
theorem skew_principal (ξ : Vec n A) (a b : Fin n) :
    principal D T ξ a b = -principal D T ξ b a := by
  simp only [principal,Theory.conn,connection,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def remainder (ξ : Vec n A) (a : Fin n) :=
  T.current D ξ a - boundary D (principal D T ξ) a

theorem divergence (hc : T.Covariant D) (he : T.OnShell D) (ξ : Vec n A) :
    div D (remainder D T ξ) = 0 := by
  have hb := div_boundary D (skew_principal D T ξ)
  unfold div remainder
  simp only [map_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((T.conserved D hc he ξ).trans hb.symm)

theorem expand (ξ : Vec n A) (a : Fin n) :
    remainder D T ξ a =
      T.tensor.potential (T.tensorLie ξ) a + T.conn.potential (transport D T.Γ ξ) a -
        T.L * ξ a - ∑ b, ∑ i, ∑ j, D.d b (T.conn.grad a (b,i,j)) * D.d j (ξ i) := by
  unfold remainder Theory.current boundary div principal Partials.potential lie
  simp only [map_sum,Derivation.leibniz,smul_eq_mul,Fintype.sum_prod_type,
    mul_add,Finset.sum_add_distrib]
  simp only [mul_comm (D.d _ (ξ _)) (D.d _ (T.conn.grad _ _))]
  ring

/-- Tensor Lie derivatives are first order in the generator. -/
def Tensorial : Prop := ∀ i, First D (fun ξ => T.tensorLie ξ i)

theorem first (ht : Tensorial D T) (a : Fin n) :
    First D (fun ξ => remainder D T ξ a) := by
  simp only [expand, Partials.potential]
  apply First.sub
  · apply First.sub
    · apply First.add
      · apply First.sum
        exact fun i => First.mul _ (ht i)
      · apply First.sum
        exact fun s => First.mul _ (transport_first D T.Γ s)
    · exact First.mul _ (First.value D a)
  · apply First.sum
    intro b
    apply First.sum
    intro i
    apply First.sum
    exact fun j => First.mul _ (First.partialD D i j)

def charge (ξ : Vec n A) (a b : Fin n) :=
  principal D T ξ a b + lower D (remainder D T) ξ a b

theorem skew (hc : T.Covariant D) (he : T.OnShell D) (ht : Tensorial D T)
    (ξ : Vec n A) (a b : Fin n) : charge D T ξ a b = -charge D T ξ b a := by
  rw [charge,charge,skew_principal D T ξ a b,
    skew_lower D _ (divergence D T hc he) (first D T ht) ξ a b,neg_add]

theorem noether (hc : T.Covariant D) (he : T.OnShell D) (ξ : Vec n A) :
    boundary D (charge D T ξ) = T.current D ξ := by
  funext a
  have h := congrFun (exact_current D _ (divergence D T hc he) ξ) a
  unfold boundary div charge
  simp only [map_add,Finset.sum_add_distrib]
  unfold boundary div at h
  rw [h, remainder]
  exact add_sub_cancel _ _

theorem at_zero (ht : Tensorial D T) (ev : A →ₐ[ℝ] ℝ)
    (ξ : Vec n A) (hz : ∀ i, ev (ξ i) = 0) (a b : Fin n) :
    ev (charge D T ξ a b) =
      ∑ i, ∑ j, (ev (T.K a b i j) - ev (T.K b a i j)) * ev (D.d j (ξ i)) := by
  rw [charge,map_add,vanish_lower D _ (first D T ht) ev ξ hz,add_zero]
  simp only [principal,Theory.conn,connection,map_sum,map_mul,map_sub]

end
end FromAxioms.GravityCharge
