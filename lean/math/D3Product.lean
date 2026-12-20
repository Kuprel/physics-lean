import math.D3Frame

/-!
# Product quantization of finitely many spherical giants

Require the two-chart regularity test in each variable separately.
No total-degree cutoff is included. The tensor formula below uses
the orthonormal one-brane frame and all ordered lists of its labels.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Function

abbrev Config (m : ℕ) := Fin m → ℂ
abbrev ListOf (N m : ℕ) := Fin m → Slot N
abbrev Coeff (N m : ℕ) := ListOf N m → ℂ

variable {N m : ℕ}

def Regular (N : ℕ) (f : Config m → ℂ) :=
  ∀ (i : Fin m) (x : Config m), Quantized N (fun z => f (update x i z))

def tensor (a : ListOf N m) (x : Config m) := ∏ i, monomial (a i) (x i)

def synthesis (p : Coeff N m) (x : Config m) := ∑ a, p a * tensor a x

theorem combine {ι : Type*} [Fintype ι] (b : ι → ℂ) {f : ι → ℂ → ℂ}
    (h : ∀ i, Quantized N (f i)) : Quantized N (fun z => ∑ i, b i * f i z) := by
  choose a ha using fun i => complete (h i)
  suffices frame (fun j => ∑ i, b i * a i j) = (fun z => ∑ i, b i * f i z) by
    rw [← this]
    exact in_frame _
  funext z
  simp_rw [← ha,frame_sum,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem single_regular (a : ListOf N m) (i : Fin m) (x : Config m) :
    Quantized N (fun z => tensor a (update x i z)) := by
  let c := (∏ j ∈ Finset.univ.erase i, monomial (a j) (x j)) * factor (a i)
  have e : (fun z => tensor a (update x i z)) = fun z => c * z^(a i).val := by
    funext z
    rw [tensor,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),update_self,monomial]
    unfold c
    rw [mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e,chart_rule]
  have h := Nat.le_of_lt_succ (a i).isLt
  refine ⟨by fun_prop,fun z => c * z^(N-(a i).val),by fun_prop,fun w hw => ?_⟩
  dsimp only
  rw [inv_pow,pow_sub₀ _ hw h]
  ring

theorem regular_synthesis (p : Coeff N m) : Regular N (synthesis p) :=
  fun i x => combine p (f := fun a z => tensor a (update x i z)) (fun a => single_regular a i x)

theorem split (p : Coeff N (m+1)) (z : ℂ) (x : Config m) :
    synthesis p (Fin.cons z x) =
      frame (fun j => synthesis (fun a => p (Fin.cons j a)) x) z := by
  rw [synthesis,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Slot N)),
    Fintype.sum_prod_type,frame_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [synthesis,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  change p (Fin.cons j a) * tensor (Fin.cons j a) (Fin.cons z x) = _
  simp only [tensor,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem single_slot (a : ListOf N 0) (p : Coeff N 0) (x : Config 0) :
    synthesis p x = p a := by
  rw [synthesis,Fintype.sum_unique]
  simp [tensor]
  exact congrArg p (Subsingleton.elim _ _)

theorem faithful : Function.Injective (synthesis (N := N) (m := m)) := by
  induction m with
  | zero =>
    intro p q e
    funext a
    rw [← single_slot a p 0,← single_slot a q 0,e]
  | succ m ih =>
    intro p q e
    have d (x : Config m) : (fun j => synthesis (fun a => p (Fin.cons j a)) x) =
        (fun j => synthesis (fun a => q (Fin.cons j a)) x) := by
      have eq (z : ℂ) := congrFun e (Fin.cons z x)
      simp_rw [split] at eq
      simpa only [recover] using congrArg (decode N) (funext eq)
    funext a
    have h := @ih (fun u => p (Fin.cons (a 0) u)) (fun u => q (Fin.cons (a 0) u))
      (funext fun x => congrFun (d x) (a 0))
    simpa only [Fin.cons_self_tail] using congrFun h (Fin.tail a)

theorem Regular.first {f : Config (m+1) → ℂ} (h : Regular N f) (x : Config m) :
    Quantized N (fun z => f (Fin.cons z x)) := by
  simpa only [Fin.update_cons_zero] using h 0 (Fin.cons (0:ℂ) x)

theorem Regular.tail {f : Config (m+1) → ℂ} (h : Regular N f) (j : Slot N) :
    Regular N (fun x : Config m => decode N (fun z => f (Fin.cons z x)) j) := by
  intro i x
  simp only [decode,Fin.cons_update]
  exact combine (weights j) (f := fun l z => f (update (Fin.cons (points N l) x) i.succ z))
    (fun l => h _ _)

theorem Regular.expand {f : Config m → ℂ} (h : Regular N f) :
    ∃ p : Coeff N m, synthesis p = f := by
  induction m with
  | zero =>
    refine ⟨fun _ => f 0,funext fun z => ?_⟩
    rw [single_slot 0]
    exact congrArg f (Subsingleton.elim _ _)
  | succ m ih =>
    choose a ha using fun j => ih (h.tail j)
    refine ⟨fun u => a (u 0) (Fin.tail u),funext fun x => ?_⟩
    rw [← Fin.cons_self_tail x,split]
    simp only [Fin.cons_zero,Fin.tail_cons,ha]
    exact congrFun (reconstruct (h.first (Fin.tail x))) (x 0)

theorem product_basis (N : ℕ) (f : Config m → ℂ) :
    Regular N f ↔ ∃! p : Coeff N m, synthesis p = f := by
  constructor
  · intro h
    obtain ⟨p,e⟩ := h.expand
    exact ⟨p,e,fun q d => faithful (d.trans e.symm)⟩
  rintro ⟨p,rfl,_⟩
  exact regular_synthesis p

end
end Theory.Giant
