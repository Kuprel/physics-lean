import math.BilocalOperators

/-!
# Repeated pair insertions and the deformed ladder

On a single mode of unit norm the lowering coefficient in the
unnormalized tower is k(1+2(k−1)/D). Its difference across two
neighbouring levels is 1+4k/D. The same formulas give mixed
moments without a normalization hypothesis on either packet.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open SingletMinor SingletFamilies WordOperators
open scoped InnerProductSpace

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {x : I → H} {f : Prep I → K} {t : ℂ}

def tower (i : I) (k : ℕ) : Prep I := ⟨k,fun _ => i⟩
def twice (i : I) : Fin 2 → I := fun _ => i

def rate (t : ℂ) (k : ℕ) := (k:ℂ) * (1+2*((k:ℂ)-1)*t)

theorem rate_succ (t : ℂ) (k : ℕ) : rate t (k+1) = (k+1:ℂ)*(1+2*k*t) := by
  simp [rate]

theorem rate_difference (t : ℂ) (k : ℕ) :
    rate t (k+1) - rate t k = 1+4*k*t := by rw [rate_succ,rate]; ring

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
theorem rise (i : I) (f : Prep I → K) (k : ℕ) :
    create (twice i) f (tower i k) = f (tower i (k+1)) := by
  unfold create tower
  apply congrArg f
  congr 1
  funext l
  obtain ⟨j,u⟩ := l
  cases j using Fin.cases <;> simp [prepend,twice]

theorem fall (t : ℂ) (x : I → H) (i j : I) (f : Prep I → K) (k : ℕ) :
    annihilate t x (twice i) f (tower j (k+1)) =
      (rate t (k+1) * ⟪x i,x j⟫_ℂ ^ 2) • f (tower j k) := by
  have a (u : More k) : survivor (fun _ => j) u = fun _ => j := rfl
  have b (u : More k) (s : Slots k) : connect (fun _ => j) u s = fun _ => j := rfl
  simp only [tower,annihilate,erasePair,a,b,closeValue,tieValue,tip,twice,Function.comp_apply,
    Finset.sum_const,Finset.card_univ,More,Slots,SingletClusters.Legs,Fintype.card_prod,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,← add_smul,rate_succ]
  congr 1
  push_cast
  ring

theorem mixed_step (s : Realizes t x f) (i j : I) (k : ℕ) :
    ⟪f (tower i (k+1)),f (tower j (k+1))⟫_ℂ =
      rate t (k+1) * ⟪x i,x j⟫_ℂ ^ 2 * ⟪f (tower i k),f (tower j k)⟫_ℂ := by
  rw [← rise i f k,test _ s,fall,inner_smul_right]

def pairFactor (t : ℂ) (k : ℕ) := ∏ j ∈ Finset.range k, (1+2*(j:ℂ)*t)

theorem tower_inner (s : Realizes t x f) (i j : I) (k : ℕ) :
    ⟪f (tower i k),f (tower j k)⟫_ℂ =
      (k.factorial:ℂ) * pairFactor t k * ⟪x i,x j⟫_ℂ ^ (2*k) := by
  induction k with
  | zero =>
    rw [tower,tower,s.same]
    simp [kernel,SingletLoops.series,SingletLoops.value,SingletLoops.deficit,
      pairFactor]
  | succ k h =>
    rw [mixed_step s,h,rate_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.mul_succ,pow_add,pairFactor,pairFactor,Finset.prod_range_succ]
    ring

end
end Theory.PairRemoval
