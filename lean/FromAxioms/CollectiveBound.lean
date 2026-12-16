import FromAxioms.ChannelWords
import FromAxioms.Landauer

/-!
# A converse for collective decoding

A correlated distribution on input words is allowed. The information
of the word ensemble is subadditive by the entropy of its marginals
and additivity on each product state. A collective POVM then satisfies
the Holevo and Fano bounds.
-/
namespace FromAxioms.CollectiveBound
open Matrix Shannon Holevo Composite ChannelWords Schumacher GreedyPacking Real
open scoped Kronecker ComplexOrder
noncomputable section

variable {X D A B J : Type} [Fintype X] [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype J]
  {p : J → ℝ} {W : X → Matrix D D ℂ}

def values (W : X → Matrix D D ℂ) : Set ℝ :=
  {s | ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ chi p W = s}

theorem zero_value [Nonempty X] : 0 ∈ values W := by
  classical
  let x := Classical.arbitrary X
  exact ⟨fun i => if x = i then 1 else 0,fun i => by dsimp; split <;> simp, by simp,
    by simp [chi,average,ite_smul,ite_mul]⟩

theorem letter {b : ℝ} (hb : b ∈ upperBounds (values W))
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (x : J → X) :
    chi p (fun i => W (x i)) ≤ b := by
  classical
  let q := fun y => ∑ i with x i = y, p i
  have push {T : Type} [AddCommMonoid T] [Module ℝ T] (f : X → T) :
      (∑ y, q y • f y) = ∑ i, p i • f (x i) := by
    simp only [q, Finset.sum_smul,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have v : ∑ y, q y = 1 := by simpa [hs] using push (fun _ => (1:ℝ))
  have eq : chi q W = chi p (fun i => W (x i)) := by
    unfold chi average
    rw [push W]
    simp only [← smul_eq_mul]
    rw [push (fun i => vonNeumann 1 (W i))]
  exact hb ⟨q,fun _ => Finset.sum_nonneg fun i _ => hp i,v,eq⟩

theorem pair {U : J → Matrix A A ℂ} {V : J → Matrix B B ℂ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hu : ∀ i, (U i).PosSemidef) (tu : ∀ i, (U i).trace = 1)
    (hv : ∀ i, (V i).PosSemidef) (tv : ∀ i, (V i).trace = 1) :
    chi p (fun i => U i ⊗ₖ V i) ≤ chi p U + chi p V := by
  let T := fun i => U i ⊗ₖ V i
  have pos : ∀ i, (T i).PosSemidef := fun i => (hu i).kronecker (hv i)
  have nt : ∀ i, (T i).trace = 1 := by simp [T,trace_kronecker,tu,tv]
  have e : ptraceB (average p T) = average p U := by
    have h (i) : ptraceB (T i) = U i := by simp [T,ptraceB_kronecker,tv]
    ext a b
    simp only [ptraceB,average,Matrix.sum_apply,Matrix.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum]
    exact congrArg (fun M => p i • M a b) (h i)
  have f : ptraceA (average p T) = average p V := by
    have h (i) : ptraceA (T i) = V i := by simp [T,ptraceA_kronecker,tu]
    ext a b
    simp only [ptraceA,average,Matrix.sum_apply,Matrix.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum]
    exact congrArg (fun M => p i • M a b) (h i)
  have sub := vonNeumann_subadd 1 zero_lt_one (average_pos hp pos) (average_trace hs nt)
  rw [e,f] at sub
  have prod (i) := Landauer.product_entropy zero_lt_one (hu i) (tu i) (hv i) (tv i)
  simp only [chi,prod,mul_add,Finset.sum_add_distrib]
  unfold T at sub
  linarith

theorem reorder {U : J → Matrix A A ℂ} (e : B ≃ A)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, (U i).PosSemidef) :
    chi p (fun i => (U i).submatrix e e) ≤ chi p U := by
  let R := Matrix.of fun i j => if e i = j then (1:ℂ) else 0
  have r : Rᴴ * R = 1 := by
    ext i j
    obtain ⟨a,rfl⟩ := e.surjective i
    simp [R,Matrix.mul_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single a] <;> simp_all
  have rr (M : Matrix A A ℂ) : R * M * Rᴴ = M.submatrix e e := by
    ext i j
    simp [R,Matrix.mul_apply,eq_comm]
  have h := chi_evolve_le (K := fun _ : Unit => R) (by simpa) hp hu
  simpa [QuantumChannels.evolve,rr] using h

theorem words {b : ℝ} (hb : b ∈ upperBounds (values W))
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hw : ∀ i, (W i).PosSemidef) (ht : ∀ i, (W i).trace = 1)
    {n : ℕ} (w : J → Word X n) :
    chi p (fun i => tensor W (w i)) ≤ n*b := by
  induction n with
  | zero =>
    have bound := chi_le_log hp hs (fun i => tensor_pos hw (w i)) (fun i => tensor_trace ht (w i))
    simpa [Word] using bound
  | succ n ih =>
    let u := fun j => w j 0
    let v := fun j (i : Fin n) => w j i.succ
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => D)).symm
    let T := fun j => W (u j) ⊗ₖ tensor W (v j)
    have eq : (fun i => tensor W (w i)) = fun i => (T i).submatrix e e := by
      funext j
      ext a b
      rw [tensor,of_apply,Fin.prod_univ_succ]
      rfl
    rw [eq,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*b)]
    apply (reorder (U := T) e hp (fun i => (hw _).kronecker (tensor_pos hw _))).trans
    exact (pair hp hs (fun i => hw (u i)) (fun i => ht (u i))
      (fun i => tensor_pos hw (v i)) (fun i => tensor_trace ht (v i))).trans
      (add_le_add (letter hb hp hs u) (ih v))

/-- The prior is uniform on messages. Arbitrary codeword assignments,
including repeated words, and arbitrary joint measurements are covered. -/
theorem converse [Nonempty X] {b ε : ℝ} (hb : b ∈ upperBounds (values W))
    (hw : ∀ i, (W i).PosSemidef) (ht : ∀ i, (W i).trace = 1)
    {n k : ℕ} (hk : 0 < k) (hc : code (fun x : Word X n => tensor W x) k ε) :
    (1-ε) * log k ≤ n*b + log 2 := by
  have nn : 0 ≤ b := hb zero_value
  by_cases h : k = 1
  · simp only [h,Nat.cast_one,log_one,mul_zero]
    exact add_nonneg (by positivity) (log_nonneg (by norm_num))
  obtain ⟨w,E,he,es,succ⟩ := hc
  let V := fun i => tensor W (w i)
  let P := fun i => readout E (V i)
  let u := Fano.uniform (Fin k)
  have card : 2 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
  have un : ∑ i, u i = 1 := Fano.uniform_sum (by omega)
  have meas i := measurement_odds (V i) (tensor_pos hw _) (tensor_trace ht _) E he es
  have hp : ∀ i y, 0 ≤ P i y := fun i => (meas i).1
  have hs : ∀ i, ∑ y, P i y = 1 := fun i => (meas i).2
  let d := Fano.error u P id
  have dn : 0 ≤ d := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (Fano.uniform_nonneg _) (hp i y)
  have good : 1-ε ≤ ∑ i, u i * P i i := succ
  have err : d ≤ ε := by
    have eq : (∑ i, u i * P i i) + d = 1 := by
      unfold d Fano.error
      rw [← Finset.sum_add_distrib]
      trans ∑ y, ∑ i, u i * P i y
      · exact Finset.sum_congr rfl fun y _ => Finset.add_sum_erase _
          (fun i => u i * P i y) (Finset.mem_univ y)
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,hs,mul_one,un]
    linarith
  have hi : log k - binEntropy d - d * log ((k:ℝ) - 1) ≤ n*b := by
    simpa only [Fintype.card_fin] using
      (Fano.fano card hp hs id).trans ((holevo Fano.uniform_nonneg
        (fun i => tensor_pos hw (w i)) he es).trans (words hb Fano.uniform_nonneg un hw ht w))
  have k1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have e := (mul_le_mul_of_nonneg_left (log_le_log (sub_pos.mpr k1)
    (sub_le_self _ zero_le_one)) dn).trans (mul_le_mul_of_nonneg_right err (log_nonneg k1.le))
  linarith [binEntropy_le_log_two (p := d)]

end
end FromAxioms.CollectiveBound
