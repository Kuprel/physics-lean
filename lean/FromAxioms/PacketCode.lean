import FromAxioms.Thermal

/-!
# Radiation words with independent thermal statistics on small subsets

A mask is a polynomial of degree below n. The constant and linear
coefficients of the transmitted polynomial fix its sign and encode the
message. A packet reports a square, so the number of preimages of the
reported symbol supplies its Gibbs weight. Interpolation gives the full
product law on every set of at most n packets. Its complement still
determines both the message and the entire mask.

This file treats words and frequencies. Coherent superposition and
partial traces require a separate argument.
-/
namespace FromAxioms.PacketCode
open Polynomial Finset Thermal Real
noncomputable section

variable {F : Type} [Field F] {P D A : Type} {n : ℕ}

abbrev Mask (F : Type) [Field F] (n : ℕ) := ↥(degreeLT F n)

scoped instance maskFinite [Fintype F] : Fintype (Mask F n) :=
  Fintype.ofEquiv (Fin n → F) (degreeLTEquiv F n).toEquiv.symm

def poly (a : F) (r : Mask F n) : F[X] := 1 + X * (C a + X * r.val)

private theorem bound (a : F) (r : Mask F n) :
    ((poly a r)^2).natDegree ≤ 2*(n+2) := by
  rw [natDegree_pow]
  refine Nat.mul_le_mul_left _ (natDegree_add_le_of_degree_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X, Nat.add_comm]
  refine Nat.succ_le_succ (natDegree_add_le_of_degree_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X, Nat.add_comm]
  exact Nat.succ_le_succ (natDegree_le_of_degree_le (mem_degreeLT.mp r.property).le)

private theorem recover {a b : F} {r u : Mask F n}
    (eq : (poly a r)^2 = (poly b u)^2) : a = b ∧ r = u := by
  have hp : poly a r = poly b u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact h
    have h1 : (1 : F) = -1 := by simpa [poly] using congrArg (eval 0) h
    have h2 := congrArg (fun z => C z * poly b u) h1
    simp only [map_one,map_neg,one_mul,neg_mul] at h2
    exact h.trans h2.symm
  have ht := mul_left_cancel₀ (X_ne_zero (R := F)) (add_left_cancel hp)
  have he : a = b := by simpa using congrArg (eval 0) ht
  subst b
  exact ⟨rfl,Subtype.ext (mul_left_cancel₀ X_ne_zero (add_left_cancel ht))⟩

variable [Fintype P] [DecidableEq P] [DecidableEq F]
variable (x : P ↪ F) (e : D ↪ F) (out : F → A)

def word (m : D) (r : Mask F n) (j : P) := out ((poly (e m) r).eval (x j))

theorem distance (hsq : ∀ a b, out a = out b → a^2 = b^2)
    (hlen : 3*n+5 ≤ Fintype.card P) (s : Finset P) (hs : s.card ≤ n)
    {m l : D} {r u : Mask F n}
    (h : ∀ j, j ∉ s → word x e out m r j = word x e out l u j) :
    m = l ∧ r = u := by
  let t := sᶜ.image x
  have hd (a : F) (v : Mask F n) : ((poly a v)^2).degree < (t.card : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    have hc : 2*(n+2) < t.card := by
      rw [show t = sᶜ.image x from rfl,card_image_of_injective _ x.injective,card_compl]
      omega
    exact_mod_cast (bound a v).trans_lt hc
  have he := eq_of_degrees_lt_of_eval_finset_eq t (hd (e m) r) (hd (e l) u) (by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    rw [eval_pow,eval_pow]
    exact hsq _ _ (h j (mem_compl.mp hj)))
  have hr := recover he
  exact ⟨e.injective hr.1,hr.2⟩

omit [Fintype P] [DecidableEq F] in
private theorem shift (hx : ∀ j, x j ≠ 0) (m : D)
    (s : Finset P) (hs : s.card ≤ n) (z : s → F) :
    ∃ u : Mask F n, ∀ r : Mask F n, ∀ j : s,
      (poly (e m) (r+u)).eval (x j) = (poly (e m) r).eval (x j) + z j := by
  let v := fun j : s => x j
  let w := fun j : s => z j / (x j)^2
  have hv : Set.InjOn v (↑(univ : Finset s)) :=
    fun _ _ _ _ h => Subtype.ext (x.injective h)
  have hl : (Lagrange.interpolate univ v w) ∈ degreeLT F n := by
    rw [mem_degreeLT]
    apply lt_of_lt_of_le (Lagrange.degree_interpolate_lt w hv)
    simpa using hs
  refine ⟨⟨_,hl⟩,fun r j => ?_⟩
  have hh := Lagrange.eval_interpolate_at_node w hv (mem_univ j)
  change eval (x j) _ = z j / (x j)^2 at hh
  simp only [poly,Submodule.coe_add,eval_add,eval_mul,eval_X,eval_C,eval_one,hh]
  field_simp [hx j]
  ring
variable [Fintype F]

private theorem average {R B : Type} [Fintype R] [Nonempty R] [Fintype B] [AddGroup B]
    (v : R → B) (h : ∀ z, ∃ σ : Equiv.Perm R, ∀ i, v (σ i) = v i + z) (f : B → ℝ) :
    (∑ i, f (v i)) / Fintype.card R = (∑ z, f z) / Fintype.card B := by
  refine (div_eq_div_iff (by positivity) (by positivity)).mpr ?_
  have he (z : B) : (∑ i, f (v i)) = ∑ i, f (v i + z) := by
    obtain ⟨σ,hσ⟩ := h z
    simp_rw [← hσ]
    exact (Equiv.sum_comp σ (fun i => f (v i))).symm
  have he' (i : R) : (∑ z, f (v i + z)) = ∑ z, f z := Equiv.sum_comp (Equiv.addLeft (v i)) f
  calc
    _ = ∑ _ : B, ∑ i : R, f (v i) := by simp [mul_comm]
    _ = ∑ z : B, ∑ i, f (v i + z) := sum_congr rfl (fun z _ => he z)
    _ = _ := by rw [sum_comm]; simp_rw [he']; simp [mul_comm]

variable [DecidableEq A] [Fintype A]

def weight (a : A) : ℝ := ∑ b : F, if out b = a then (1 : ℝ) else 0

def energy (T : ℝ) (a : A) : ℝ := T * (log (Fintype.card F) - log (weight out a))

omit [Field F] [DecidableEq F] in
theorem thermal (ho : Function.Surjective out) {T : ℝ} (ht : 0 < T) (a : A) :
    weight out a / (Fintype.card F : ℝ) = gibbs (energy out T) 1 T a := by
  have hp (z : A) : 0 < weight out z := by
    obtain ⟨b,rfl⟩ := ho z
    exact sum_pos' (fun _ _ => by split <;> norm_num) ⟨b,mem_univ b,by simp⟩
  have hw : ∑ z, weight out z = (Fintype.card F : ℝ) := by
    unfold weight
    rw [sum_comm]
    simp
  rw [← hw]
  apply gibbs_from_bath _ _ _ _ (log (Fintype.card F)) hp
  intro z
  rw [energy,one_mul,mul_div_cancel_left₀ _ ht.ne',sub_sub_cancel]

omit [Fintype P] [DecidableEq F] in
theorem marginal (hx : ∀ j, x j ≠ 0) (ho : Function.Surjective out)
    (T : P → ℝ) (ht : ∀ j, 0 < T j) (m : D) (s : Finset P) (hs : s.card ≤ n)
    (a : s → A) :
    (∑ r : Mask F n, if (fun j : s => word x e out m r j) = a then (1:ℝ) else 0) /
      Fintype.card (Mask F n) =
      ∏ j : s, gibbs (energy out (T j)) 1 (T j) (a j) := by
  let v := fun (r : Mask F n) (j : s) => (poly (e m) r).eval (x j)
  let f := fun b : s → F => if (fun j => out (b j)) = a then (1:ℝ) else 0
  have h (z : s → F) : ∃ σ : Equiv.Perm (Mask F n), ∀ i, v (σ i) = v i + z := by
    obtain ⟨u,hu⟩ := shift x e hx m s hs z
    exact ⟨Equiv.addRight u,fun i => funext (hu i)⟩
  refine (average v h f).trans ?_
  simp_rw [← thermal out ho (ht _)]
  rw [prod_div_distrib,Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]
  congr 1
  unfold weight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  by_cases hb : (fun j => out (b j)) = a
  · simp [f,show ∀ j, out (b j) = a j from fun j => congrFun hb j]
  · have hd : ∃ j, out (b j) ≠ a j := not_forall.mp (fun he => hb (funext he))
    obtain ⟨j,hj⟩ := hd
    rw [prod_eq_zero (mem_univ j) (if_neg hj)]
    exact if_neg hb

end
end FromAxioms.PacketCode
