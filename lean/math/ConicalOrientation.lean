import math.ConicalClockStates

/-!
# The cost in information of losing the charge orientation
-/
namespace Theory.ThermalSphere.Clocks
noncomputable section
set_option autoImplicit false
open Set Real
open ThermalCircle (System State left right plus minus)

def reflectOne : State → State
  | .inl u => .inl ⟨u.val.swap,by
      have b := u.property
      change (-1:ℝ)^(u.val.1.card+u.val.2.card) = 1 at b
      change (-1:ℝ)^(u.val.2.card+u.val.1.card) = 1
      rw [Nat.add_comm,b]⟩
  | .inr u => .inr u.swap

variable {n : ℕ} {L E F t : ℝ} {R : Sites}

def reflect (u : System n) : System n := fun i => reflectOne (u i)

theorem twice (u : System n) : reflect (reflect u) = u := by
  funext i
  change reflectOne (reflectOne (u i)) = u i
  cases u i <;> rfl

theorem flip_pair (u : System n) :
    plus n (reflect u) = minus n u ∧ minus n (reflect u) = plus n u := by
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    change left (reflectOne (u i)) = right (u i)
    cases u i <;> rfl
  apply Finset.sum_congr rfl
  intro i _
  change right (reflectOne (u i)) = left (u i)
  cases u i <;> rfl

theorem reverse (hn : 0 < n) (hL : 0 < L) (E F : ℝ) :
    reflect '' states n L E F = states n L F E := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [states_iff hn hL,(flip_pair v).1,(flip_pair v).2]
    exact ((states_iff hn hL _).mp hv).symm
  intro h
  refine ⟨reflect u,?_,twice u⟩
  rw [states_iff hn hL,(flip_pair u).1,(flip_pair u).2]
  exact ((states_iff hn hL _).mp h).symm

theorem opposite (hn : 0 < n) (hL : 0 < L) (e : E ≠ F) :
    Disjoint (states n L E F) (states n L F E) := by
  rw [Set.disjoint_left]
  intro u h k
  exact e (((states_iff hn hL u).mp h).1.symm.trans ((states_iff hn hL u).mp k).1)

theorem multiplicity (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) (ht : 0 < t) (f : (states n L E F).Finite) :
    let U := possible R n L (survey R n L E F t)
    U.Finite ∧ U.ncard = (if E = F then 1 else 2) * (states n L E F).ncard := by
  dsimp only
  rw [states_of_record hn hL he hf hr ht]
  have g : (states n L F E).Finite := by
    rw [← reverse hn hL E F]
    exact f.image _
  refine ⟨f.union g,?_⟩
  split
  next e => rw [e,union_self,one_mul]
  next e =>
    rw [ncard_union_eq (opposite hn hL e) f g,← reverse hn hL E F,
      ncard_image_of_injective _ (Function.Involutive.injective (fun u => twice u)),two_mul]

theorem entropy_cost (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F)
    (hr : outer n L E F < R.a) (ht : 0 < t) (f : (states n L E F).Finite)
    (x : 0 < (states n L E F).ncard) :
    log ((possible R n L (survey R n L E F t)).ncard:ℝ) =
      log ((states n L E F).ncard:ℝ) + if E = F then 0 else log 2 := by
  rw [(multiplicity hn hL he hf hr ht f).2]
  by_cases e : E = F
  · rw [ite_eq_left e,one_mul,ite_eq_left e,add_zero]
  rw [ite_eq_right e,Nat.cast_mul,ite_eq_right e,Nat.cast_ofNat,log_mul (by norm_num)
    (by positivity),add_comm]

end
end Theory.ThermalSphere.Clocks
