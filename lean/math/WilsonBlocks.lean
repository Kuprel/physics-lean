import math.WilsonTrain
import math.WilsonAmplitude

/-!
# Blocks on the lattice

The matrices of a block are read off from the links g of the time slice 1 (`look`). The transports
without noise (`plain`) and with noise (`noisy`) act on functions of the slices 0 and 1, and
`Limit.chain_step` is the exact one-step inequality for the product of M translated blocks.
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud
open Theory.WilsonWords Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  {V : (κ → Matrix N N ℂ) → Matrix I I ℂ} {g : κ → Cell} {b : ℝ} {r : ℕ}

/-- The links of M translated blocks. -/
def spots (g : κ → Cell) (r M : ℕ) (p : Fin M × κ) : Cell :=
  ((g p.2).1 + ahead (p.1 * r),(g p.2).2)

omit [Fintype κ] [DecidableEq κ] in
theorem spots_injective (gi : Function.Injective g) (hg : ∀ e, 0 ≤ (g e).1 1 ∧ (g e).1 1 < r)
    (M : ℕ) : Function.Injective (spots g r M) := by
  rintro ⟨j,e⟩ ⟨k,f⟩ h
  have a : (g e).1 1 + (j * r : ℕ) = (g f).1 1 + (k * r : ℕ) := by
    have := congrArg (fun q : Cell => q.1 1) h
    simpa only [spots,Pi.add_apply,ahead_side] using this
  have be := hg e
  have bf := hg f
  have jk : (j : ℕ) = k := by
    push_cast at a
    rcases lt_trichotomy (j : ℕ) k with q | q | q
    · have : ((j : ℕ) : ℤ) + 1 ≤ k := by exact_mod_cast q
      nlinarith only [this,a,be,bf]
    · exact q
    have : ((k : ℕ) : ℤ) + 1 ≤ j := by exact_mod_cast q
    nlinarith only [this,a,be,bf]
  have jk' : j = k := Fin.ext jk
  subst jk'
  have h' : (((g e).1 + ahead (j * r),(g e).2) : Cell) = ((g f).1 + ahead (j * r),(g f).2) := h
  obtain ⟨s,t⟩ := Prod.mk.inj h'
  exact Prod.ext rfl (gi (Prod.ext (add_right_cancel s) t))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] [Fintype κ] [DecidableEq κ] in
theorem look_spots_zero (M : ℕ) (z : Cell → G) :
    (fun e => look R (spots g r (M+1)) z (0,e)) = look R g z := by
  funext e
  refine congrArg (fun q => R.ρ (z q)) (Prod.ext ?_ rfl)
  change (g e).1 + ahead (0*r) = _
  rw [Nat.zero_mul,ahead,zero_smul,add_zero]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] [Fintype κ] [DecidableEq κ] in
theorem look_spots_succ (M : ℕ) (z : Cell → G) :
    (fun p : Fin M × κ => look R (spots g r (M+1)) z (p.1.succ,p.2)) =
      look R (spots g r M) (shift (ahead r) z) := by
  funext p
  refine congrArg (fun q => R.ρ (z q)) (Prod.ext ?_ rfl)
  change (g p.2).1 + ahead ((p.1.succ : ℕ) * r) = (g p.2).1 + ahead (p.1 * r) + ahead r
  rw [Fin.val_succ,Nat.succ_mul,ahead_add,add_assoc]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] [Fintype κ] [DecidableEq κ] in
/-- The product of blocks is the product of the translates. -/
theorem chain_stack (M : ℕ) (z : Cell → G) :
    chain V M (look R (spots g r M) z) = stack (fun z => V (look R g z)) r M z := by
  induction M generalizing z with
  | zero => rfl
  | succ M ih =>
    change V _ * chain V M _ = V _ * stack _ r M _
    rw [look_spots_zero,look_spots_succ,ih]

/-- The transport between the slices 0 and 1 without noise. -/
def plain (R : Colour G N) (g : κ → Cell) (hV : Mild fun m => ofMat (V m)) :
    C(Cell → G,Frob I →L[ℝ] Frob I) :=
  ⟨fun z => sand (V (look R g (fold z))) (V (look R g z)),by
    have c : Continuous V := toMat_cont.comp hV.1
    have cu := look_cont (R := R) g
    exact sand_cont (c.comp (cu.comp fold_cont)) (c.comp cu)⟩

omit [Extra] [Nonempty N] [DecidableEq κ] in
theorem smear_cont {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
    (hb : 0 < b) {A B : (κ → Matrix N N ℂ) → Matrix I I ℂ} (hA : Mild fun m => ofMat (A m))
    (hB : Mild fun m => ofMat (B m)) {u v : X → κ → Matrix N N ℂ} (cu : Continuous u)
    (cv : Continuous v) : Continuous fun x => smear b A B (u x) (v x) := by
  have cA : Continuous A := toMat_cont.comp hA.1
  have cB : Continuous B := toMat_cont.comp hB.1
  refine Even.cont (F := fun x y => sand (A (u x + y)) (B (v x + y))) ?_ hb
    (fun x => sand_cont (by fun_prop) (by fun_prop)) (fun y => sand_cont (by fun_prop) (by fun_prop))
  obtain ⟨C,a,hC,ha,k⟩ := Even.shift hA cu
  obtain ⟨C',a',hC',ha',k'⟩ := Even.shift hB cv
  refine ⟨C*C',a+a',by positivity,by positivity,fun x y => (sand_norm _ _).trans
    ((mul_le_mul (k x y) (k' x y) (norm_nonneg _) (by positivity)).trans_eq ?_)⟩
  rw [add_mul,Real.exp_add]
  ring

/-- The transport between the slices 0 and 1 with noise. -/
def noisy (R : Colour G N) (g : κ → Cell) (hb : 0 < b) (hV : Mild fun m => ofMat (V m)) :
    C(Cell → G,Frob I →L[ℝ] Frob I) :=
  ⟨fun z => smear b V V (look R g (fold z)) (look R g z),by
    have : FirstCountableTopology (Cell → G) :=
      TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
    exact smear_cont hb hV hV ((look_cont g).comp fold_cont) (look_cont g)⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nonempty N] [DecidableEq κ] in
theorem climb_noisy (hb : 0 < b) (hV : Mild fun m => ofMat (V m)) (M : ℕ) (z : Cell → G) :
    climb (noisy R g hb hV) r M z =
      smear b (chain V M) (chain V M) (look R (spots g r M) (fold z))
        (look R (spots g r M) z) := by
  induction M generalizing z with
  | zero => exact (chain_none b hb _ _).symm
  | succ M ih =>
    rw [chain_mean hb hV,look_spots_zero,look_spots_zero,look_spots_succ,look_spots_succ,
      ← fold_shift (ahead_time r),← ih]
    rfl

/-- The identity matrix as a constant function. -/
def unity (G I : Type) [TopologicalSpace G] [Fintype I] [DecidableEq I] : C(Cell → G,Frob I) :=
  ContinuousMap.const _ (ofMat 1)

/-- **The exact one-step inequality for a product of blocks.** -/
theorem _root_.Theory.WilsonVacuum.Limit.chain_step [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hβ : 0 < β) (hb : 0 < β / Fintype.card N) (gi : Function.Injective g)
    (hg : ∀ e, (g e).1 0 = 1 ∧ (g e).2 ≠ 0 ∧ 0 ≤ (g e).1 1 ∧ (g e).1 1 < r)
    (hV : Mild fun m => ofMat (V m)) (lV : Lines fun m => ofMat (V m)) (M : ℕ) :
    2 * ∫ z, ‖ofMat (stack (fun z => V (look R g z)) r M z)‖^2 ∂P.map axial ≤
      pr P (Frob I) (unity G I) (((trans (noisy R g hb hV) r)^M) (unity G I)) +
        ∫ z, ⟪ofMat (stack (fun z => V (look R g z)) r M (fold z)),
          ofMat (stack (fun z => V (look R g z)) r M z)⟫_ℝ ∂P.map axial := by
  have k := h.noise_step hβ (spots_injective gi (fun e => (hg e).2.2) M) (g := spots g r M)
    (fun p => ⟨by
      change (g p.2).1 0 + ahead (p.1 * r) 0 = 1
      rw [ahead_time,add_zero,(hg p.2).1],(hg p.2).2.1⟩) (chain_mild hV M) (chain_lines lV M)
  simp only [chain_stack] at k
  refine k.trans_eq (congrArg₂ _ ?_ ?_)
  · rw [pr_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [echo_smear hb (chain_mild hV M),trans_pow,climb_noisy]
    rfl
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact real_inner_comm _ _

end

end
end Theory.WilsonLoom
