import FromAxioms.OrbitalVariation

/-! # Weak Hartree–Fock equations on a form domain

A rotation of one orbital interacts with the other occupied orbitals.
The direct and exchange terms of its self-interaction cancel.
-/
namespace FromAxioms.OrbitalVariation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Interaction (B : H → H → H → ℂ) : Prop where
  herm : ∀ u, Herm (B u)
  exchange : ∀ u v, B u v v = B v u u
  cancel : ∀ u v, B u u v = 0

def subenergy (A : H → H → ℂ) (B : H → H → H → ℂ) (u : ι → H) (s : Finset ι) :=
  (∑ i ∈ s, A (u i) (u i)) + (1/2:ℂ) * ∑ i ∈ s, ∑ j ∈ s, B (u j) (u i) (u i)
def energy (A : H → H → ℂ) (B : H → H → H → ℂ) (u : ι → H) :=
  subenergy A B u Finset.univ
def fockForm (A : H → H → ℂ) (B : H → H → H → ℂ) (u : ι → H) (s : Finset ι) (x y : H) :=
  A x y + ∑ j ∈ s, B (u j) x y

variable {A : H → H → ℂ} {B : H → H → H → ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem field_form (ha : Herm A) (hb : Interaction B) (u : ι → H) (s : Finset ι) :
    Herm (fockForm A B u s) := by
  constructor
  · intro x y
    simp only [fockForm,map_add,map_sum,ha.symm x y,fun i => (hb.herm (u i)).symm x y]
  · intro x y z
    simp only [fockForm,ha.add,fun i => (hb.herm (u i)).add x y z,Finset.sum_add_distrib]
    ring
  · intro x y c
    simp only [fockForm,ha.smul,fun i => (hb.herm (u i)).smul x y c,mul_add,Finset.mul_sum]

theorem remove_one (hb : Interaction B) (u : ι → H) (i : ι) (x : H) :
    energy A B (Function.update u i x) =
      subenergy A B u (Finset.univ.erase i) + fockForm A B u (Finset.univ.erase i) x x := by
  let s := Finset.univ.erase i
  let v := Function.update u i x
  have e : Finset.univ = insert i s := (Finset.insert_erase (Finset.mem_univ i)).symm
  have ho : i ∉ s := Finset.notMem_erase _ _
  have same (j) (hj : j ∈ s) : v j = u j := Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have vi : v i = x := Function.update_self _ _ _
  have linear : (∑ j, A (v j) (v j)) = A x x + ∑ j ∈ s, A (u j) (u j) := by
    rw [e,Finset.sum_insert ho,vi]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [same j hj])
  have pair (y : H) :
      (∑ j, B (v j) y y) = B x y y + ∑ j ∈ s, B (u j) y y := by
    rw [e,Finset.sum_insert ho,vi]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [same j hj])
  have double : (∑ j, ∑ k, B (v k) (v j) (v j)) =
      (∑ k ∈ s, B (u k) x x) +
      ∑ j ∈ s, (B (u j) x x + ∑ k ∈ s, B (u k) (u j) (u j)) := by
    simp_rw [pair]
    rw [e,Finset.sum_insert ho,vi,hb.cancel,zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [same j hj,hb.exchange x])
  change subenergy A B v Finset.univ = subenergy A B u s + fockForm A B u s x x
  rw [subenergy,linear,double,Finset.sum_add_distrib,subenergy,fockForm]
  ring

theorem equations (ha : Herm A) (hb : Interaction B) {u : ι → H}
    (hu : Orthonormal ℂ u) (h : Stationary (energy A B) u) :
    ∃ L : Matrix ι ι ℂ, L.IsHermitian ∧
      ∀ (i : ι) (v : H), fockForm A B u Finset.univ (u i) v =
        ∑ j, ⟪u j,v⟫_ℂ * L i j := by
  have hf := field_form ha hb u Finset.univ
  refine ⟨Matrix.of (fun i j => fockForm A B u Finset.univ (u i) (u j)), ?_,?_⟩
  · ext i j
    exact (hf.symm (u j) (u i)).symm
  intro i v
  apply weak_eq hu hf
  intro z hz
  have hv := variation hu i h (field_form ha hb u (Finset.univ.erase i))
    ⟨_,remove_one hb u i⟩ hz
  rw [fockForm,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hb.cancel,zero_add]
  exact hv
end
end FromAxioms.OrbitalVariation
