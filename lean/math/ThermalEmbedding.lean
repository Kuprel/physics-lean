import math.ThermalRaising
import math.ThermalCopies

/-!
# Injection from a lower-energy set into a fixed pair of levels

The side information consists of five bits per copy and two integer
totals. The output is a state of the original diagonal spectrum.
-/
namespace Theory.ThermalCircle.Exact
noncomputable section
set_option autoImplicit false
open Finset

variable {n : ℕ} {x y : Lane n}

def join (hx : Valid x) (hy : Valid y) : System n :=
  fun i => Sum.inl ⟨(x i,y i),((hx i).2.add (hy i).2).neg_one_pow⟩

theorem joined (hx : Valid x) (hy : Valid y) :
    plus n (join hx hy) = total x - (n:ℝ)/48 ∧ minus n (join hx hy) = total y - (n:ℝ)/48 := by
  have a (z : Lane n) (hz : Valid z) :
      (∑ i, energy (1/2) (-1/48) (z i)) = total z - (n:ℝ)/48 := by
    have b (i) : energy (1/2) (-1/48) (z i) = -1/48 + cost (z i) := by
      rw [energy,cost_real (hz i).2]
    simp only [b,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      total,Nat.cast_sum]
    ring
  exact ⟨a _ hx,a _ hy⟩

def lane (f : Pair → Modes) (u : System n) : Lane n := fun i => pack (f (raw (u i)))
theorem valid (f : Pair → Modes) (u : System n) : Valid (lane f u) := fun _ => complete _

theorem budget (f : Pair → Modes) (u : System n) :
    (total (lane f u) : ℝ) ≤ (∑ i, side f (u i)) + 3*n := by
  have h := Finset.sum_le_sum (s := univ) (fun i _ => bound f (u i))
  simpa only [total,lane,Nat.cast_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_comm (n:ℝ)] using h

def filled (j : Fin n) (A : ℕ) (f : Pair → Modes) (u : System n) :=
  boost j (A-total (lane f u)) (lane f u)

theorem filled_valid (j : Fin n) (A : ℕ) (f : Pair → Modes) (u : System n) :
    Valid (filled j A f u) := boosted (valid _ _) _ _

def place (j : Fin n) (A B : ℕ) (u : System n) :=
  join (filled_valid j A Prod.fst u) (filled_valid j B Prod.snd u)

def encode (j : Fin n) (A B : ℕ) (u : System n) :=
  (place j A B u,tag ∘ u,total (lane Prod.fst u),total (lane Prod.snd u))

theorem same_lane {u v : System n} (j : Fin n) (A : ℕ) (f : Pair → Modes)
    (b : total (lane f u) = total (lane f v))
    (q : filled j A f u = filled j A f v) : lane f u = lane f v := by
  rw [filled,filled,b] at q
  exact unboost (valid _ _) (valid _ _) q

theorem injective (j : Fin n) (A B : ℕ) : Function.Injective (encode j A B) := by
  intro u v h
  simp only [encode,Prod.mk.injEq] at h
  obtain ⟨q,k,l,r⟩ := h
  have e : ∀ i, raw (place j A B u i) = raw (place j A B v i) :=
    fun i => congrArg raw (congrFun q i)
  have a := same_lane j A Prod.fst l (funext fun i => congrArg Prod.fst (e i))
  have b := same_lane j B Prod.snd r (funext fun i => congrArg Prod.snd (e i))
  funext i
  exact restore (congrFun k i) (congrFun a i) (congrFun b i)

/-- Level numbers count excitation above the antiperiodic vacuum. -/
def fixed (n A B : ℕ) : Set (System n) :=
  {u | plus n u = (A:ℝ) - n/48 ∧ minus n u = (B:ℝ) - n/48}

theorem at_target (j : Fin n) {A B : ℕ} (u : System n)
    (a : total (lane Prod.fst u) ≤ A) (b : total (lane Prod.snd u) ≤ B) :
    place j A B u ∈ fixed n A B := by
  have h := joined (filled_valid j A Prod.fst u) (filled_valid j B Prod.snd u)
  rw [fixed,Set.mem_ofPred_eq,place,h.1,h.2,filled,filled,spent (valid _ _),spent (valid _ _),
    Nat.add_sub_of_le a,Nat.add_sub_of_le b]
  exact ⟨rfl,rfl⟩

end
end Theory.ThermalCircle.Exact
