import math.D3Occupations

/-!
# Vacuum and elementary brane states

Specify the vacuum as the unique zero-brane configuration and a
single brane by its actual angular wave. The occupation map then
sends them to the empty and single-quantum configurations.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Pattern BosonLevels
open scoped Classical

variable {N : ℕ} {P : Slot N → Prop}

def zeroIndex (P : Slot N → Prop) : Index P :=
  ⟨0,⟨fun _ => 0,by simp⟩,fun _ h => False.elim (lt_irrefl _ h)⟩

def oneIndex (j : Slot N) (h : P j) : Index P :=
  ⟨1,profile (fun _ => j),by
    intro k hk
    obtain ⟨_,rfl⟩ := (occupied _ _).mp hk
    exact h⟩

def vacuum (P : Slot N → Prop) : States P := basis (zeroIndex P)
def single (j : Slot N) (h : P j) : States P := basis (oneIndex j h)

theorem unique_order {m : ℕ} [Subsingleton (Fin m)] (p : Profile N m) :
    divisor p = 1 := by
  have s : Subsingleton (orbit p) := by
    constructor
    intro a b
    obtain ⟨σ,e⟩ := same.mp (a.property.trans b.property.symm)
    apply Subtype.ext
    exact e.trans (funext fun i => congrArg b.val (Subsingleton.elim _ _))
  have d : multiplicity p = 1 := by
    have := positive p
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr s) this
  simp [divisor,d]

theorem value_zero (x : Config 0) : wave (vacuum P) 0 x = 1 := by
  let a : ListOf N 0 := 0
  have e : profile a = (zeroIndex P).2.val := Pattern.ext fun j =>
    Nat.eq_zero_of_not_pos fun d => by
      obtain ⟨i,_⟩ := (occupied a j).mp d
      exact Fin.elim0 i
  rw [wave,realize,symmetrize,single_slot a,spread,unique_order (profile a),div_one,e]
  refine (row_hit (P := P) (vacuum P) 0 ((zeroIndex P).2)).trans ?_
  change vacuum P (zeroIndex P) = 1
  rw [← read_basis]
  exact inner_self_eq_one_of_norm_eq_one (orthonormal.1 _)

theorem value_one (j : Slot N) (h : P j) (x : Config 1) :
    wave (single j h) 1 x = monomial j (x 0) := by
  let a : ListOf N 1 := fun _ => j
  have e : profile a = (oneIndex j h).2.val := rfl
  rw [wave,realize,symmetrize,synthesis,Finset.sum_eq_single a]
  · rw [spread,unique_order (profile a),div_one,e]
    have t : row (P := P) (single j h) 1 (oneIndex j h).2.val = single j h (oneIndex j h) :=
      row_hit _ 1 (oneIndex j h).2
    rw [t]
    have u : single j h (oneIndex j h) = 1 := by
      rw [← read_basis]
      exact inner_self_eq_one_of_norm_eq_one (orthonormal.1 _)
    change single j h (oneIndex j h) * tensor a x = _
    simp [u,tensor,a]
  · intro b _ ne
    rw [spread,row]
    split_ifs with q
    · have d : (⟨1,profile b,q⟩ : Index P) ≠ oneIndex j h := by
        intro g
        have p : profile b = profile a := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp g).2)
        obtain ⟨σ,u⟩ := same.mp p
        exact ne u
      simp [single,basis,DiagonalEnergy.ket,lp.single_apply,d]
    simp
  exact fun u => False.elim (u (Finset.mem_univ _))

variable {I : Type} [Fintype I] (e : I ↪ Slot N) (h : Set.range e = {j | P j})

theorem empty_map : occupationUnitary e h (vacuum P) = basis 0 := by
  have d : occupations e (zeroIndex P) = 0 := by ext; rfl
  rw [← d]
  exact OccupationEmbedding.on_basis
    (Equiv.ofBijective _ (occupations_bijective e h)).toEmbedding _

theorem charge_map [DecidableEq I] (i : I) (hi : P (e i)) :
    occupationUnitary e h (single (e i) hi) = basis (Finsupp.single i 1) := by
  have d : occupations e (oneIndex (e i) hi) = Finsupp.single i 1 := by
    ext k
    change Fintype.card {l : Fin 1 // e i = e k} = _
    by_cases z : i = k
    · subst k; simp
    simp [e.injective.eq_iff,z,Finsupp.single_eq_of_ne (Ne.symm z)]
  rw [← d]
  exact OccupationEmbedding.on_basis
    (Equiv.ofBijective _ (occupations_bijective e h)).toEmbedding _

end
end Theory.Giant
