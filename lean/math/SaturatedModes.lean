import math.CoupledWaves

/-!
# Saturation of the energy and angular charge bound

All extra excitation numbers are nonnegative. Equality with the
signed charge singles out one label at each integer degree ≥ 2.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false

def primary (j : ℕ) : Label where
  outer := (0,0,0)
  inner := (↑(j+2 : ℕ),(0,0,0),0)
  radial := 0
  branch := .s
  min := by simp [deg5,deg3]; omega

theorem primary_k (j : ℕ) : k (primary j) = j+2 := by simp [k,primary,deg5,deg3]; omega

theorem primary_energy (j : ℕ) : energy (primary j) = j+2 := by
  rw [energy,dimension,primary_k]
  simp [primary,deg3,offset]

theorem primary_charge (j : ℕ) : charge (primary j) = ↑(j+2 : ℕ) := rfl

theorem primary_injective : Function.Injective primary := by
  intro i j e
  have f := congrArg energy e
  rwa [primary_energy,primary_energy,Nat.add_right_cancel_iff] at f

theorem bound (i : Label) : (charge i).natAbs ≤ energy i :=
  le_trans (show (charge i).natAbs ≤ k i by unfold charge k deg5; omega)
    ((indices i).2.1.trans (indices i).2.2)

theorem signed (i : Label) : charge i ≤ (energy i : ℤ) := by
  have := bound i
  omega

theorem saturated (i : Label) : charge i = (energy i : ℤ) ↔ i ∈ Set.range primary := by
  constructor
  · rcases i with ⟨⟨a,b,c⟩,⟨m,⟨u,v,w⟩,q⟩,r,br,h⟩
    simp only [charge,energy,dimension,k,deg3,deg5] at h ⊢
    intro e
    have p : br = .s := by cases br <;> simp only [offset] at e <;> first | rfl | omega
    have ma : 2 ≤ m := by omega
    have m' : (↑(m.toNat - 2 + 2 : ℕ) : ℤ) = m := by omega
    have z : a = 0 ∧ b = 0 ∧ c = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 ∧ q = 0 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := z
    subst br
    refine ⟨m.toNat-2,?_⟩
    simp only [primary,m']
  · rintro ⟨j,rfl⟩
    rw [primary_charge,primary_energy]

theorem unique_saturated (p : ℕ) (hp : 2 ≤ p) :
    ∃! i, energy i = p ∧ charge i = (p:ℤ) := by
  refine ⟨primary (p-2),by simp only [primary_energy,primary_charge,Nat.sub_add_cancel hp,and_self],
    fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := (saturated i).mp (by rw [hi.1,hi.2])
  apply congrArg primary
  have e := hi.1
  rw [primary_energy] at e
  omega

end
end Theory.KaluzaKlein
