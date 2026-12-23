import math.WilsonLoom
import math.WilsonCharges

/-!
# Products of looms

The product of M translates of the matrix of a loom is an observable whose parts have static
charges at the distance r M (`Loom.charged`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonCharge
open Theory.WilsonTension Theory.WilsonStrongCoupling
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G Λ Ω N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [Fintype Λ] [DecidableEq Λ] [Fintype Ω] {r : ℕ} (T : Loom G Λ Ω r) (R : Colour G N)

/-- The matrix of the loom in the slice 0. -/
def Loom.base (x : Cell → G) : Matrix (Λ × N) (Λ × N) ℂ :=
  T.block fun e : T.links => R.ρ (x e)

theorem Loom.base_up (z : Cell → G) : T.block (look R T.spot z) = T.base R (shift (unit 0) z) := rfl

theorem Loom.base_down (z : Cell → G) : T.block (look R T.spot (fold z)) = T.base R z := by
  refine congrArg T.block (funext fun e => congrArg (fun q => R.ρ (z q)) (Prod.ext (funext fun b => ?_)
    rfl))
  have a := (T.flat_links e.1 e.2).1
  by_cases k : b = 0
  · subst k
    simp [opp,Loom.spot,a,unit]
  simp [opp,Loom.spot,k,unit]

omit [Group G] in
omit [TopologicalSpace G] in
theorem stack_shift {I : Type} [Fintype I] [DecidableEq I] (U : (Cell → G) → Matrix I I ℂ)
    (a : Axis → ℤ) (n : ℕ) (z : Cell → G) :
    stack (fun z => U (shift a z)) r n z = stack U r n (shift a z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change U (shift a z) * stack (fun z => U (shift a z)) r n (shift (ahead r) z) =
      U (shift a z) * stack U r n (shift (ahead r) (shift a z))
    rw [ih,shift_shift,shift_shift,add_comm]

theorem Loom.stack_up (M : ℕ) (z : Cell → G) :
    stack (fun z => T.block (look R T.spot z)) r M z = stack (T.base R) r M (shift (unit 0) z) :=
  stack_shift (T.base R) (unit 0) M z

theorem Loom.stack_down (M : ℕ) (z : Cell → G) :
    stack (fun z => T.block (look R T.spot z)) r M (fold z) = stack (T.base R) r M z := by
  rw [← stack_fold]
  simp only [T.base_down]

/-- The links of M translates in the slice 0. -/
def Loom.strip (M : ℕ) : Finset Cell :=
  (Finset.range M).biUnion fun j => T.links.image (moved (ahead (j*r)))

omit [TopologicalSpace G] [DecidableEq Λ] in
theorem Loom.strip_flat (M : ℕ) : ∀ e ∈ T.strip M, e.1 0 = 0 ∧ e.2 ≠ 0 ∧ 0 ≤ e.1 1 ∧
    e.1 1 < (M*r : ℕ) := fun e he => by
  obtain ⟨j,hj,q⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp q
  obtain ⟨a,b,c,d⟩ := T.flat_links i hi
  have s : (moved (ahead (j*r)) i).1 1 = i.1 1 + (j*r : ℕ) := by
    change i.1 1 + ahead (j*r) 1 = _
    rw [ahead_side]
  have t : (moved (ahead (j*r)) i).1 0 = i.1 0 := by
    change i.1 0 + ahead (j*r) 0 = _
    rw [ahead_time,add_zero]
  have u : (j+1)*r ≤ M*r := Nat.mul_le_mul_right r (Finset.mem_range.mp hj)
  have v : (j+1)*r = j*r + r := by ring
  refine ⟨t.trans a,b,?_,?_⟩
  · rw [s]
    positivity
  rw [s]
  have w : ((j*r + r : ℕ) : ℤ) ≤ (M*r : ℕ) := by exact_mod_cast v ▸ u
  rw [Nat.cast_add] at w
  linarith only [d,w]

theorem Loom.base_uses {x y : Cell → G} (h : ∀ e ∈ T.links, R.ρ (x e) = R.ρ (y e)) :
    T.base R x = T.base R y := congrArg T.block (funext fun e => h e.1 e.2)

theorem Loom.stack_uses (M : ℕ) {x y : Cell → G} (h : ∀ e ∈ T.strip M, R.ρ (x e) = R.ρ (y e)) :
    stack (T.base R) r M x = stack (T.base R) r M y := by
  induction M generalizing x y with
  | zero => rfl
  | succ M ih =>
    change T.base R x * stack _ r M _ = T.base R y * stack _ r M _
    rw [T.base_uses R fun e he => h e (Finset.mem_biUnion.mpr ⟨0,by simp,Finset.mem_image.mpr
      ⟨e,he,Prod.ext (by change e.1 + ahead (0*r) = _; rw [Nat.zero_mul,ahead,zero_smul,add_zero])
        rfl⟩⟩),ih fun e he => ?_]
    obtain ⟨j,hj,q⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp q
    have s : moved (ahead (j*r)) i = ((moved (ahead (j*r)) i).1,i.2) := rfl
    refine h ((moved (ahead (j*r)) i).1 + ahead r,i.2) (Finset.mem_biUnion.mpr
      ⟨j+1,Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)),
        Finset.mem_image.mpr ⟨i,hi,Prod.ext ?_ rfl⟩⟩)
    change i.1 + ahead ((j+1)*r) = i.1 + ahead (j*r) + ahead r
    rw [Nat.succ_mul,ahead_add,add_assoc]

theorem Loom.cut_base (h k : Λ) (x : Cell → G) :
    cut h k (T.base R x) = ∑ ω, share Λ Ω • R.ρ (hol (T.way h k ω) x) := by
  rw [base,T.cut_block]
  refine Finset.sum_congr rfl fun ω _ => congrArg _ ?_
  rw [hol_word]
  refine Eq.trans (word_inside (T.letters h k ω) fun c => R.ρ (x c)) ?_
  rw [letters,inside_val]

/-- The parts are covariant under gauge transformations. -/
theorem Loom.stack_gauge (M : ℕ) (h k : Λ) (g : (Axis → ℤ) → G) (x : Cell → G) :
    cut h k (stack (T.base R) r M (regauge g x)) = R.ρ (g (T.site h)) *
      cut h k (stack (T.base R) r M x) * R.ρ (g (T.site k + ahead (M*r)))⁻¹ := by
  induction M generalizing h k g x with
  | zero =>
    change cut h k 1 = _ * cut h k 1 * _
    rw [cut_one,Nat.zero_mul,ahead,zero_smul,add_zero]
    split_ifs with e
    · subst e
      rw [mul_one,← map_mul,mul_inv_cancel,map_one]
    rw [mul_zero,zero_mul]
  | succ M ih =>
    change cut h k (T.base R _ * stack _ r M _) = _ * cut h k (T.base R _ * stack _ r M _) * _
    rw [cut_mul,cut_mul,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a : cut h l (T.base R (regauge g x)) =
        R.ρ (g (T.site h)) * cut h l (T.base R x) * R.ρ (g (T.site l + ahead r))⁻¹ := by
      rw [T.cut_base,T.cut_base,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [(T.route h l ω).gauge,map_mul,map_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [a,shift_regauge',ih,Nat.succ_mul,ahead_add,add_assoc]
    have c : R.ρ (g (T.site l + ahead r))⁻¹ * R.ρ (g (T.site l + ahead r)) = 1 := by
      rw [← map_mul,inv_mul_cancel,map_one]
    calc _ = R.ρ (g (T.site h)) * cut h l (T.base R x) * (R.ρ (g (T.site l + ahead r))⁻¹ *
        R.ρ (g (T.site l + ahead r))) * cut l k (stack (T.base R) r M (shift (ahead r) x)) *
          R.ρ (g (T.site k + (ahead (M*r) + ahead r)))⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [c]; simp only [Matrix.mul_assoc,Matrix.one_mul]

variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem Loom.base_cont : Continuous (T.base R) :=
  (toMat_cont.comp T.block_mild.1).comp (continuous_pi fun _ => R.cont.comp (continuous_apply _))

omit [IsTopologicalGroup G] in
/-- The parts of the product have static charges. -/
theorem Loom.charged (M : ℕ) (h k : Λ) :
    Charged R (T.strip M) (T.site h) (T.site k + ahead (M*r))
      fun x => cut h k (stack (T.base R) r M x) where
  cont := (stack_cont (T.base_cont R) r M).matrix_submatrix _ _
  base e he := ⟨(T.strip_flat M e he).1,(T.strip_flat M e he).2.1⟩
  start := T.time h
  stop := by
    rw [Pi.add_apply,T.time,ahead_time,add_zero]
  uses x y l := congrArg (cut h k) (T.stack_uses R M fun e he => congrArg R.ρ (l e he))
  gauge := T.stack_gauge R M h k

end

end
end Theory.WilsonLoom
