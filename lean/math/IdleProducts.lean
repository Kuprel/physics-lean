import math.IdleRoutes

/-!
# Inserting a spectator into a product reading

The other inputs retain their relative order. For the second placement
the old last site becomes the new last site, bypassing the spectator.
-/
namespace Theory.IdlePlacement
noncomputable section
open StateCount ManyTables ManyBitPauli PairWigner QuantumTheory ModelOperations
open TableLocality LocalExperiments StateAutomorphisms
open scoped TensorProduct ComplexOrder

variable {n : ℕ}

theorem prod_split (e : Equiv.Perm (Fin (n+2))) (f : Fin (n+2) → ℂ) :
    ∏ k, f k = (∏ k : Fin (n+1), f (e k.castSucc)) * f (e (Fin.last _)) := by
  rw [← Equiv.prod_comp e f,Fin.prod_univ_castSucc]

theorem others_entry {m : ℕ} {i j : Fin m} (h : i ≠ j)
    (a : Fin m → BitMat) (B : Mat) (x y : Bits m) :
    place h (others i j a) B x y = B (x i,x j) (y i,y j) *
      ∏ k, if k ≠ i ∧ k ≠ j then a k (x k) (y k) else 1 := by
  rw [← Finset.prod_filter,Finset.prod_subtype _ (p := fun k => k ≠ i ∧ k ≠ j)
    (fun k => by simp) (fun k => a k (x k) (y k))]
  rfl

theorem place_split (e : Equiv.Perm (Fin (n+2))) {i j : Fin (n+1)} (h : i ≠ j)
    (a : Fin (n+2) → BitMat) (B : Mat) (x y : Bits (n+2)) :
    place (e.injective.ne (Fin.castSucc_injective _ |>.ne h))
        (others (e i.castSucc) (e j.castSucc) a) B x y =
      place h (others i j (fun k => a (e k.castSucc))) B
        (Fin.init (x ∘ e)) (Fin.init (y ∘ e)) *
      a (e (Fin.last _)) (x (e (Fin.last _))) (y (e (Fin.last _))) := by
  rw [others_entry,prod_split e,others_entry,mul_assoc]
  simp [Fin.init,Ne.symm (Fin.castSucc_ne_last i),Ne.symm (Fin.castSucc_ne_last j)]

variable {F : ℕ → StateCount.System} {T : Tables F} {b : Sites F}
local notation "V" => StateCount.System.Space (F 2)

/-- A product probe can be split in the chosen order. The tensor
factors here are vectors in the span, so the lemma assumes no device
or preparation for permuting a correlated state. -/
theorem split_probe (hn : 1 ≤ n) (p : Position)
    (axes : p = .previous → b (n+1) = b n)
    (a : Fin (n+2) → BitMat) (ha : ∀ i, a i ∈ densities (Fin 2))
    {z : (F (size (n+1))).Space} (hz : matrix T b (n+1) z = piKron a) :
    let e := order n p
    ∃ (u : (F (size n)).Space) (v : V), read T n p z = u ⊗ₜ[ℝ] v ∧
      matrix T b n u = piKron (fun k => a (e k.castSucc)) ∧
      (b (n+1) v).val = a (e (Fin.last _)) := by
  intro e
  let c (k : Fin (n+1)) := a (e k.castSucc)
  have herm : (piKron c).IsHermitian := by
    rw [Matrix.IsHermitian,piKron_star]
    exact congrArg piKron (funext fun k => (ha _).1.isHermitian.eq)
  obtain ⟨u,hu⟩ := matrix_onto T b herm
  obtain ⟨v,hv⟩ := (b (n+1)).surjective
    ⟨a (e (Fin.last _)),QuantumCone.hermitian_mem_span (ha _).1.isHermitian⟩
  refine ⟨u,v,?_,hu,congrArg Subtype.val hv⟩
  apply (read T n p).eq_symm_apply.mp
  apply matrix_injective T b (n+1)
  ext i j
  rw [hz,read_entry T b hn p axes,hu,hv,piKron_apply,piKron_apply,prod_split e]
  rfl

variable {O : Family F} {D : PairFromModel.Changes} {J : Chart}

/-- Extend a gate by a single spectator, choosing only the position
which leaves its two ports active. -/
theorem step_at (hn : 1 ≤ n) {p : Position}
    (axes : p = .previous → b (n+1) = b n) (idle : At T O n p)
    {k : Fin (n+1)} {hk : 0 ≠ k} (small : LocalUseAt T b n D J (O (size n)) k hk)
    {j : Fin (n+2)} {hj : 0 ≠ j} (eq : order n p k.castSucc = j) :
    LocalUseAt T b (n+1) D J (O (size (n+1))) j hj := by
  intro R hr
  let e := order n p
  have zero : e (Fin.castSucc (0 : Fin (n+1))) = 0 := order_zero hn p
  obtain ⟨g,hg,act⟩ := small R hr
  obtain ⟨f,hf,ext⟩ := idle g hg
  refine ⟨f,hf,fun a ha B hb run z hz => ?_⟩
  obtain ⟨u,v,splitZ,hu,hv⟩ := split_probe hn p axes a ha hz
  have moved : f z = (read T n p).symm (g u ⊗ₜ[ℝ] v) := by
    rw [LinearEquiv.eq_symm_apply,ext,splitZ,TensorProduct.map_tmul]
    rfl
  let c (i : Fin (n+1)) := a (e i.castSucc)
  have ek : e k.castSucc = j := eq
  have h := act c (fun i => ha _) B hb (by unfold c; rw [zero,ek]; exact run) u hu
  ext x y
  rw [moved,read_entry T b hn p axes,h,hv]
  have out := place_split e hk a B x y
  rw [others_entry,zero,ek] at out
  rw [others_entry hj]
  exact out.symm

/-- A sequence of extensions carries the implementation to its
actual endpoint, including when the final insertions use either slot. -/
theorem lift_along (hn : 1 ≤ n) (slots : ℕ → Position)
    (axes : ∀ m, 1 ≤ m → m < n → slots m = .previous → b (m+1) = b m)
    (idle : ∀ m, 1 ≤ m → m < n → At T O m (slots m))
    (base : LocalUse T b 1 D J (O 4)) :
    ∀ h, LocalUseAt T b n D J (O (size n)) (partner slots n) h := by
  let P (m : ℕ) (k : Fin (m+1)) :=
    ∀ hk, LocalUseAt T b m D J (O (size m)) k hk
  apply along slots hn P (base 1)
  intro m hm lt small hj
  have hk : 0 ≠ partner slots m := by
    intro e
    apply hj
    rw [← e]
    exact (order_zero hm _).symm
  exact step_at hm (axes m hm lt) (idle m hm lt) (small hk) rfl

/-- A single route uses one insertion per extra bit. Only the
coordinates up to the selected partner must agree. -/
theorem lift_to (hn : 1 ≤ n) (j : Fin (n+1)) (hj : 0 ≠ j)
    (axes : ∀ m, 1 ≤ m → m < j.val → b (m+1) = b m)
    (idle : ∀ m, 1 ≤ m → m < n → At T O m (insertion m j.val))
    (base : LocalUse T b 1 D J (O 4)) : LocalUseAt T b n D J (O (size n)) j hj := by
  have act := lift_along hn (fun m => insertion m j.val) (b := b) (fun m hm _ h => by
    apply axes m hm
    by_contra bad
    simp [insertion,bad] at h) idle base
  rw [insertion_reaches hn j hj] at act
  exact act hj

/-- Iterating a one-bit extension is enough for a whole register.
The only pair operation that must already be implemented is on two bits. -/
theorem lift_pair (axes : Coherent b)
    (idle : ∀ n, 1 ≤ n → ∀ p, At T O n p) (base : LocalUse T b 1 D J (O 4)) :
    PairAccess T O b D J :=
  fun _ hn j hj => lift_to hn j hj (fun _ hm _ => axes.succ hm)
    (fun m hm _ => idle m hm _) base

end
end Theory.IdlePlacement
