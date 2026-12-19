import math.IdleProducts
import math.StarGates

/-!
# Moving an idle bit using the original pair actions

A device that exchanges the last two coordinates supplies the second
placement of an idle bit. Three two-bit exchanges through the first site
implement this device, even when the calibration at the first site uses
different axes. The argument compares operators on the full span.
-/
namespace Theory.IdlePlacement
noncomputable section
open StateCount ManyTables ManyBitPauli PairWigner QuantumTheory ModelOperations
open LocalExperiments StarGates RegisterPair KadisonWigner Matrix
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tables F} {b : Sites F}
    {O : Family F} {n : ℕ}

/-- Appending preserves every earlier route, without any condition
on the axes of the last site. Thus the last site is the only possible
failure when full routing at this width is impossible. -/
theorem only_last_missing {D : PairFromModel.Changes} {J : Chart}
    (hn : 1 ≤ n) (append : At T O n .last)
    (small : LocalUse T b n D J (O (size n)))
    (missing : ¬ LocalUse T b (n+1) D J (O (size (n+1)))) :
    ∀ j : Fin (n+2), ∀ hj : 0 ≠ j,
      LocalUseAt T b (n+1) D J (O (size (n+1))) j hj ↔ j ≠ Fin.last (n+1) := by
  have earlier (j : Fin (n+2)) (hj : 0 ≠ j) (h : j ≠ Fin.last (n+1)) :
      LocalUseAt T b (n+1) D J (O (size (n+1))) j hj := by
    let k := j.castPred h
    have eq : k.castSucc = j := Fin.castSucc_castPred j h
    have hk : 0 ≠ k := fun z => hj ((congrArg Fin.castSucc z).trans eq)
    exact step_at hn (by simp) append (small k hk) eq
  intro j hj
  refine ⟨fun use eq => missing ?_,earlier j hj⟩
  intro l hl
  by_cases h : l = Fin.last (n+1)
  · obtain rfl := h.trans eq.symm
    exact use
  exact earlier l hl h

theorem flip_adj {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    (onPair h flipGate)ᴴ = onPair h flipGate := by
  have eq : flipGateᴴ = flipGate := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [flipGate,Prod.mk.injEq,eq_comm,and_comm]
  rw [onPair,conjTranspose_submatrix,conjTranspose_kronecker,conjTranspose_one,eq]

/-- The exchange is a consequence of the pair devices. -/
theorem swap_last (hn : 1 ≤ n)
    (gates : PurePairUse T b (n+1) (O (size (n+1)))) :
    ∃ σ ∈ (O (size (n+1))).changes, ∀ z i j,
      matrix T b (n+1) (σ z) i j = matrix T b (n+1) z
        (i ∘ order n .previous) (j ∘ order n .previous) := by
  have hm : (0 : Fin (n+2)) ≠ (Fin.last n).castSucc := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have hl : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
  have ne := Fin.castSucc_ne_last (Fin.last n)
  obtain ⟨f,hf,F₀⟩ := gates.action _ hm _ flip_unitary
  obtain ⟨g,hg,G₀⟩ := gates.action _ hl _ flip_unitary
  refine ⟨f ∘ₗ g ∘ₗ f,(O _).changes.mul_mem hf ((O _).changes.mul_mem hg hf),?_⟩
  intro z i j
  simp only [LinearMap.comp_apply,F₀,G₀]
  rw [← conjN_mul,← conjN_mul,route hm hl ne,conjN_apply,flip_adj,wire_conj]
  rfl

variable {σ : Module.End ℝ (F (size (n+1))).Space}

theorem swap_table (hn : 1 ≤ n) (axes : Coherent b)
    (action : ∀ z i j, matrix T b (n+1) (σ z) i j = matrix T b (n+1) z
      (i ∘ order n .previous) (j ∘ order n .previous)) :
    ∀ z, read T n .previous (σ z) = read T n .last z := by
  intro z
  obtain ⟨t,rfl⟩ := (split T n).symm.surjective z
  change _ = split T n ((split T n).symm t)
  rw [LinearEquiv.apply_symm_apply]
  induction t with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x y =>
    rw [← LinearEquiv.eq_symm_apply]
    apply matrix_injective T b (n+1)
    ext i j
    rw [action,IdlePlacement.entry,read_entry T b hn .previous (fun _ => axes.succ hn)]
    rfl

theorem previous_of_access (hn : 1 ≤ n) (axes : Coherent b)
    (append : At T O n .last) (gates : PurePairUse T b (n+1) (O (size (n+1)))) :
    At T O n .previous := by
  obtain ⟨s,hs,action⟩ := swap_last (O := O) hn gates
  have read_s := swap_table hn axes action
  have twice (z) : s (s z) = z := by
    apply matrix_injective T b (n+1)
    ext i j
    rw [action,action]
    have eq (x : Bits (n+2)) : (x ∘ order n .previous) ∘ order n .previous = x := by
      funext k
      simp [order]
    rw [eq,eq]
  intro g hg
  obtain ⟨f,hf,e⟩ := append g hg
  refine ⟨s ∘ₗ f ∘ₗ s,(O _).changes.mul_mem hs ((O _).changes.mul_mem hf hs),fun z => ?_⟩
  simp only [LinearMap.comp_apply,read_s,e]
  rw [← read_s (s z),twice]

/-- The full register requirement and the placement rule imply one
another in a coherent calibration with the complete pair group. The
original two-bit operation is distinguished from routing it. -/
theorem routing_iff (axes : Coherent b) {D : PairFromModel.Changes} {J : Chart}
    (supply : ∀ U : Mat, Uᴴ * U = 1 → U ∈ PairGates.available D J) :
    (PairAccess T O b D J ∧ ∀ n, 1 ≤ n → At T O n .last) ↔
      (LocalUse T b 1 D J (O 4) ∧ ∀ n, 1 ≤ n → ∀ p, At T O n p) := by
  constructor
  · rintro ⟨pair,append⟩
    refine ⟨pair 1 le_rfl,fun n hn p => ?_⟩
    cases p with
    | last => exact append n hn
    | previous =>
      exact previous_of_access hn axes (append n hn)
        (LocalUse.pure_pairs (D := D) (J := J) (pair (n+1) (by omega)) supply)
  · rintro ⟨base,idle⟩
    exact ⟨lift_pair axes idle base,fun n hn => idle n hn .last⟩

end
end Theory.IdlePlacement
