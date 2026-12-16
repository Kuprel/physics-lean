import FromAxioms.VacuumFields

/-!
# Wick's rule in the lattice vacuum
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open QuantumField CompletedFock

variable {M T : Type*} [Fintype M] (A : T → M → ℂ)

def product (l : List T) : Module.End ℂ (Fock M) := (l.map (phi ∘ A)).prod

theorem prod_cons (f : T) (l : List T) : product A (f::l) = phi (A f) * product A l := rfl

theorem prod_append (p l : List T) : product A (p++l) = product A p * product A l := by
  simp [product]

def moment (l : List T) := ⟪embed (1 : Fock M),embed (product A l 1)⟫_ℂ

theorem vac : moment A [] = 1 := normalized

theorem step_down (a b : M → ℂ) (v : Fock M) :
    down a (phi b v) = cov a b • v + phi b (down a v) := by
  exact LinearMap.congr_fun (sub_eq_iff_eq_add.mp (down_phi a b)) v

theorem slide (f : T) (p l : List T) :
    ⟪embed (1 : Fock M),embed (product A p (down (A f) (product A l 1)))⟫_ℂ =
      contract (fun x y => cov (A x) (A y)) f (moment A) p l := by
  induction l generalizing p with
  | nil =>
    change ⟪_,embed (product A p (down (A f) 1))⟫_ℂ = 0
    simp [down_vac]
  | cons g l ih =>
    rw [prod_cons,Module.End.mul_apply,step_down,map_add,map_smul,map_add,map_smul,
      inner_add_right,inner_smul_right,contract,← ih,prod_append,prod_cons]
    unfold moment
    rw [prod_append]
    rfl

theorem recurrence (f : T) (l : List T) :
    moment A (f::l) = contract (fun x y => cov (A x) (A y)) f (moment A) [] l := by
  rw [← slide]
  unfold moment
  rw [prod_cons,Module.End.mul_apply,phi,LinearMap.add_apply,map_add,inner_add_right]
  have he := congrArg (starRingEnd ℂ) (adjoint (A f) (product A l 1) 1)
  rw [inner_conj_symm,inner_conj_symm,down_vac,map_zero,inner_zero_left] at he
  rw [he,zero_add]
  rfl

/-- All ordered moments, with repetitions allowed. -/
theorem lattice_wick (l : List T) :
    moment A l = wick (fun x y => cov (A x) (A y)) l :=
  (pair_eq (vac A) (recurrence A) _ _ le_rfl).symm

theorem overlap (p l : List T) :
    ⟪embed (product A p 1),embed (product A l 1)⟫_ℂ = moment A (p.reverse++l) := by
  induction p generalizing l with
  | nil => rfl
  | cons f p ih =>
    rw [prod_cons,Module.End.mul_apply,symmetric,List.reverse_cons,List.append_assoc,
      List.singleton_append,← ih,prod_cons]
    rfl


end
end FromAxioms.FreeField
