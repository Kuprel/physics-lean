import math.WilsonPurity
import math.WilsonBootstrap

/-!
# Transfer inequalities without an eigenbasis

Express a periodic product integral as a diagonal integral of powers
of a continuous kernel. In the self-adjoint case, the moment for
2n steps is the squared integral norm of the n-step kernel.

Cauchy-Schwarz gives log convexity, hence normalized log moments
decrease. Apply the elementary fourth-moment bound to the
two-copy determinant to obtain the quadratic improvement required
by the bootstrap. No assertion of injectivity or simplicity of the
spectrum is needed.
-/

set_option autoImplicit false

namespace Theory.WilsonPurity
open Set MeasureTheory ComplexConjugate
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem column_bound (a : Sheet X) (x y : X) :
    ‖glue μ a a (x,y)‖^2 ≤ (∫ t, ‖a (x,t)‖^2 ∂μ) * ∫ t, ‖a (y,t)‖^2 ∂μ := by
  let f (s : X) : C(X,ℝ) := ⟨fun t => ‖a (s,t)‖,by fun_prop⟩
  have l : ‖glue μ a a (x,y)‖ ≤ ∫ t, f x t * f y t ∂μ := by
    have e := norm_integral_le_integral_norm (μ := μ)
      (fun t => a (x,t) * conj (a (y,t)))
    simp only [norm_mul,RCLike.norm_conj] at e
    exact e
  exact (pow_le_pow_left₀ (norm_nonneg _) l 2).trans (by
    simp only [sq (‖_‖)]
    exact (realForm μ).square (f x) (f y))

theorem fourth_le (a : Sheet X) : fourth μ a ≤ (squareSize μ a)^2 := by
  let F (x : X) := ∫ t, ‖a (x,t)‖^2 ∂μ
  have c : Continuous F := by
    have h : Continuous (fun p : X × X => ‖a p‖^2) := a.continuous.norm.pow 2
    simpa only [Measure.restrict_univ,F] using continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x t => ‖a (x,t)‖^2) h isCompact_univ
  have e : squareSize μ a = ∫ x, F x ∂μ :=
    integral_prod _ ((a.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [e,sq,← integral_prod_mul]
  apply integral_mono
  · exact ((glue μ a a).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((c.comp continuous_fst).mul (c.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact fun p => column_bound μ a p.1 p.2

/-- The directional purity improves quadratically under doubling.
This is the log-free form, valid even if the integral vanishes. -/
theorem improvement (a : Sheet X) :
    2 * ((fourth μ a)^2 - fourth μ (glue μ a a)) ≤
      ((squareSize μ a)^2 - fourth μ a)^2 := by
  have h := fourth_le (μ.prod μ) (difference a)
  rw [square_difference,fourth_difference] at h
  linarith only [h]

end
end Theory.WilsonPurity

namespace Theory.WilsonChain
open WilsonPurity Set MeasureTheory ComplexConjugate
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def adj (a : Sheet X) : Sheet X := ⟨fun p => conj (a p.swap),by fun_prop⟩

theorem adj_apply (a : Sheet X) (x y : X) : adj a (x,y) = conj (a (y,x)) := rfl

theorem adj_adj (a : Sheet X) : adj (adj a) = a := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  rw [adj_apply,adj_apply,starRingEnd_self_apply]

def product (a b : Sheet X) := glue μ a (adj b)

theorem product_apply (a b : Sheet X) (x y : X) :
    product μ a b (x,y) = ∫ z, a (x,z)*b (z,y) ∂μ := by
  simp only [product,glue_apply,adj_apply,starRingEnd_self_apply]

theorem adj_product (a b : Sheet X) :
    adj (product μ a b) = product μ (adj b) (adj a) := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  simp only [adj_apply,product_apply,← integral_conj,map_mul,mul_comm (conj (a _))]

theorem product_assoc (a b c : Sheet X) :
    product μ (product μ a b) c = product μ a (product μ b c) := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  let f (s t : X) := a (x,s)*b (s,t)*c (t,y)
  have h : Continuous f.uncurry := by unfold Function.uncurry f; fun_prop
  simp only [product_apply,← integral_mul_const,← integral_const_mul]
  have e := integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ) (f := f) h
    (HasCompactSupport.of_compactSpace _)
  simpa only [f,mul_assoc] using e.symm

/-- Positive powers of a transfer kernel. The value at zero is unused. -/
def walk (a : Sheet X) : ℕ → Sheet X
  | 0 => 0
  | 1 => a
  | n+2 => product μ a (walk a (n+1))

theorem walk_succ (a : Sheet X) {n : ℕ} (h : 0 < n) :
    walk μ a (n+1) = product μ a (walk μ a n) := by
  cases n
  · omega
  · rw [walk]

theorem walk_add (a : Sheet X) {m n : ℕ} (h : 0 < m) (j : 0 < n) :
    walk μ a (m+n) = product μ (walk μ a m) (walk μ a n) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases t : m = 0
    · subst m
      rw [zero_add,add_comm 1 n,walk_succ μ a j,show walk μ a 1 = a by rw [walk]]
    rw [show m+1+n = m+n+1 by omega,walk_succ μ a (by omega : 0 < m+n),ih (by omega),
      walk_succ μ a (by omega : 0 < m),product_assoc]

theorem walk_adj {a : Sheet X} (h : adj a = a) {n : ℕ} (e : 0 < n) :
    adj (walk μ a n) = walk μ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases g : n = 0
    · subst n
      simpa [walk] using h
    have p : 0 < n := by omega
    rw [walk_succ μ a p,adj_product,h,ih p,← walk_succ μ a p]
    simpa only [show walk μ a 1 = a by rw [walk]] using (walk_add μ a p (show (0:ℕ) < 1 by decide)).symm

theorem walk_double {a : Sheet X} (h : adj a = a) {n : ℕ} (e : 0 < n) :
    walk μ a (2*n) = glue μ (walk μ a n) (walk μ a n) := by
  rw [two_mul,walk_add μ a e e,product,walk_adj μ h e]

def diagonal (a : Sheet X) := ∫ x, a (x,x) ∂μ

theorem diagonal_product (a b : Sheet X) :
    diagonal μ (product μ a b) = overlap μ a (adj b) := by
  simp only [diagonal,overlap_eq,product_apply,adj_apply,starRingEnd_self_apply]

def moment (a : Sheet X) (n : ℕ) : ℝ := squareSize μ (walk μ a n)

theorem moment_nonneg (a : Sheet X) (n : ℕ) : 0 ≤ moment μ a n := squareSize_nonneg _ _

theorem diagonal_even {a : Sheet X} (h : adj a = a) {n : ℕ} (e : 0 < n) :
    diagonal μ (walk μ a (2*n)) = (moment μ a n : ℂ) := by
  rw [two_mul,walk_add μ a e e,diagonal_product,walk_adj μ h e,overlap_self]
  rfl

theorem moment_double {a : Sheet X} (h : adj a = a) {n : ℕ} (e : 0 < n) :
    moment μ a (2*n) = fourth μ (walk μ a n) := by
  rw [moment,walk_double μ h e]
  rfl

theorem moment_bound {a : Sheet X} (h : adj a = a) {n : ℕ} (e : 0 < n) :
    moment μ a (2*n) ≤ (moment μ a n)^2 := by
  rw [moment_double μ h e]
  exact fourth_le μ _

theorem moment_step {a : Sheet X} (h : adj a = a) {n : ℕ} (e : 0 < n) :
    2 * ((moment μ a (2*n))^2 - moment μ a (2*(2*n))) ≤
      ((moment μ a n)^2 - moment μ a (2*n))^2 := by
  rw [moment_double μ h e,moment_double μ h (by omega : 0 < 2*n),walk_double μ h e]
  exact improvement μ _

theorem moment_convex {a : Sheet X} (h : adj a = a) {n : ℕ} (e : 0 < n) :
    (moment μ a (n+1))^2 ≤ moment μ a n * moment μ a (n+2) := by
  have k := diagonal_even μ h (show 0 < n+1 by omega)
  rw [show 2*(n+1) = n+(n+2) by omega,walk_add μ a e (show 0 < n+2 by omega),
    diagonal_product,walk_adj μ h (by omega : 0 < n+2)] at k
  have t := overlap_bound μ (walk μ a n) (walk μ a (n+2))
  rw [k,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (moment_nonneg _ _ _)] at t
  exact t

theorem log_convex {a : Sheet X} (h : adj a = a) (p : ∀ n, 0 < n → 0 < moment μ a n)
    {n : ℕ} (e : 0 < n) :
    2 * Real.log (moment μ a (n+1)) ≤ Real.log (moment μ a n) + Real.log (moment μ a (n+2)) := by
  have t := Real.log_le_log (pow_pos (p _ (by omega : 0 < n+1)) 2) (moment_convex μ h e)
  rwa [Real.log_pow,Nat.cast_ofNat,Real.log_mul (p _ e).ne' (p _ (by omega : 0 < n+2)).ne'] at t

theorem slope_bound {f : ℕ → ℝ} (c : ∀ n, 0 < n → 2*f (n+1) ≤ f n + f (n+2))
    {n : ℕ} (e : 0 < n) (m : ℕ) : m * (f (n+1)-f n) ≤ f (n+m)-f n := by
  have k (j : ℕ) : f (n+1)-f n ≤ f (n+j+1)-f (n+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply ih.trans
      rw [show n+(j+1) = n+j+1 by omega]
      linarith only [c (n+j) (by omega)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,show n+(m+1) = n+m+1 by omega]
    linarith only [k m,ih]

theorem normalized_log {a : Sheet X} (h : adj a = a) (p : ∀ n, 0 < n → 0 < moment μ a n)
    {n m : ℕ} (e : 0 < n) (u : n ≤ m) :
    Real.log (moment μ a m) / m ≤ Real.log (moment μ a n) / n := by
  let f := fun j => Real.log (moment μ a j)
  have l (j : ℕ) (hj : 0 < j) : f (j+1) / (j+1:ℕ) ≤ f j / j := by
    have t := slope_bound (f := f) (fun _ q => log_convex μ h p q) hj j
    have b := Real.log_le_log (p _ (by omega : 0 < 2*j)) (moment_bound μ h hj)
    rw [Real.log_pow,Nat.cast_ofNat,two_mul j] at b
    rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_succ]
    change f (j+j) ≤ 2*f j at b
    linarith only [b,t]
  induction m,u using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (l j (by omega)).trans ih

abbrev law (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

set_option backward.isDefEq.respectTransparency false in
/-- Split off the first boundary variable. -/
theorem first {n : ℕ} (f : (Fin (n+1) → X) → ℂ) (h : Continuous f) :
    (∫ w, f w ∂law μ (n+1)) = ∫ x, ∫ z, f (Fin.cons (α := fun _ : Fin (n+1) => X) x z) ∂law μ n ∂μ := by
  have t : Continuous (fun p : X × (Fin n → X) => Fin.cons (α := fun _ : Fin (n+1) => X) p.1 p.2) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_fst
    | succ j => simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd
  have q := ((measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n+1) => X) (fun _ => μ) 0).symm).integral_comp' f
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq] at q
  exact q.symm.trans (integral_prod _ ((h.comp t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)))

def string (a : Sheet X) {n : ℕ} (x y : X) (z : Fin n → X) :=
  ∏ i : Fin (n+1), a (Fin.cons (α := fun _ : Fin (n+1) => X) x z i,Fin.snoc (α := fun _ : Fin (n+1) => X) z y i)

theorem string_cons (a : Sheet X) {n : ℕ} (x y u : X) (z : Fin n → X) :
    string a x y (Fin.cons (α := fun _ : Fin (n+1) => X) u z) = a (x,u) * string a u y z := by
  rw [string,Fin.prod_univ_succ,← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.cons_zero,Fin.cons_succ,string]

theorem string_zero (a : Sheet X) (x y : X) (z : Fin 0 → X) :
    string a x y z = a (x,y) := by
  rw [string,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.snoc_zero,Finset.univ_eq_empty,Finset.prod_empty,mul_one]

theorem string_cont (a : Sheet X) {n : ℕ} (x y : X) :
    Continuous (fun z : Fin n → X => string a x y z) := by
  unfold string
  apply continuous_finsetProd
  intro i _
  apply a.continuous.comp
  apply Continuous.prodMk
  · cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_const
    | succ j => simp only [Fin.cons_succ]; exact continuous_apply j
  · cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_const
    | cast j => simp only [Fin.snoc_castSucc]; exact continuous_apply j

theorem path_formula [IsProbabilityMeasure μ] (a : Sheet X) (n : ℕ) (x y : X) :
    (∫ z, string a x y z ∂law μ n) = walk μ a (n+1) (x,y) := by
  induction n generalizing x with
  | zero =>
    simp only [string_zero,integral_const,probReal_univ,one_smul,walk]
  | succ n ih =>
    rw [first μ _ (string_cont a x y),walk,product_apply]
    simp only [string_cons,integral_const_mul,ih]

def next {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def cyclic (a : Sheet X) {n : ℕ} (f : Fin n → X) :=
  ∏ i : Fin n, a (f i,f (next i))

theorem next_cast {n : ℕ} (i : Fin n) : next i.castSucc = i.succ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (show i.val+1 < n+1 by omega)

theorem next_last (n : ℕ) : next (Fin.last n) = 0 := by
  apply Fin.ext
  exact Nat.mod_self (n+1)

theorem cyclic_cons (a : Sheet X) {n : ℕ} (x : X) (z : Fin n → X) :
    cyclic a (Fin.cons (α := fun _ : Fin (n+1) => X) x z) = string a x x z := by
  unfold cyclic string
  apply Finset.prod_congr rfl
  intro i _
  cases i using Fin.lastCases with
  | last => rw [next_last,Fin.cons_zero,Fin.snoc_last]
  | cast j => rw [next_cast,Fin.cons_succ,Fin.snoc_castSucc]

theorem cyclic_cont (a : Sheet X) (n : ℕ) : Continuous (fun f : Fin n → X => cyclic a f) := by
  unfold cyclic
  apply continuous_finsetProd
  intro i _
  exact a.continuous.comp ((continuous_apply i).prodMk (continuous_apply (next i)))

theorem periodic [IsProbabilityMeasure μ] (a : Sheet X) {n : ℕ} (b : 0 < n) :
    (∫ z, cyclic a z ∂law μ n) = diagonal μ (walk μ a n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [first μ _ (cyclic_cont _ _)]
    simp only [cyclic_cons,path_formula,diagonal]

theorem even_formula [IsProbabilityMeasure μ] {a : Sheet X} (h : adj a = a)
    {n : ℕ} (b : 0 < n) :
    (∫ z, cyclic a z ∂law μ (2*n)) = (moment μ a n : ℂ) := by
  rw [periodic μ a (by omega : 0 < 2*n),diagonal_even μ h b]

end
end Theory.WilsonChain

namespace Theory.WilsonBootstrap
open Real Filter Topology
noncomputable section

/-- Identical lengths in all directions except the chosen one. -/
def SameBase (i : Fin 4) (x y : Shape) := ∀ j, j ≠ i → y j = x j

theorem SameBase.self (i : Fin 4) (x : Shape) : SameBase i x x := fun _ _ => rfl

theorem SameBase.up (i : Fin 4) (x : Shape) : SameBase i x (WilsonBootstrap.up i x) :=
  fun _ h => ite_eq_right h

theorem SameBase.twice (i : Fin 4) (x : Shape) :
    SameBase i x (WilsonBootstrap.up i (WilsonBootstrap.up i x)) := by
  intro j h
  simp [WilsonBootstrap.up,h]

theorem SameBase.volume_eq {x y : Shape} {i : Fin 4} (h : SameBase i x y) :
    volume x * (y i).val = volume y * (x i).val := by
  let S := Finset.univ.erase i
  have a : ∏ j ∈ S, (y j).val = ∏ j ∈ S, (x j).val :=
    Finset.prod_congr rfl fun j hj => congrArg PNat.val (h j (Finset.mem_erase.mp hj).1)
  have t (z : Shape) : volume z = (∏ j ∈ S, (z j).val) * (z i).val :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [t x,t y,a,mul_right_comm]

theorem of_coordinate {f : Shape → ℝ}
    (h : ∀ (i : Fin 4) (x y : Shape), SameBase i x y → x i ≤ y i → f y ≤ f x) :
    Antitone f := by
  intro x y e
  let step (n : ℕ) : Shape := fun i => if i.val < n then y i else x i
  have o : step 0 = x := by funext i; simp [step]
  have d : step 4 = y := by funext i; simp [step,i.isLt]
  have t (n : ℕ) (hn : n ≤ 4) : f (step n) ≤ f (step 0) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      apply le_trans _ (ih (by omega))
      apply h ⟨n,by omega⟩
      · intro j hj
        have v : j.val ≠ n := fun u => hj (Fin.ext u)
        unfold step
        split_ifs <;> first | omega | rfl
      · simpa only [step,lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true] using e ⟨n,by omega⟩
  simpa only [o,d] using t 4 le_rfl

section
open WilsonChain WilsonPurity MeasureTheory

/-- A representation by even powers on any compact boundary space
gives both transfer inequalities in the chosen direction. -/
theorem directional {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {a : Sheet X} (r : adj a = a)
    {Z : Shape → ℝ} (p : ∀ x, 0 < Z x) (x : Shape) (i : Fin 4)
    (z : ∀ y, SameBase i x y → Z y = moment μ a (y i).val) :
    (∀ y, SameBase i x y → x i ≤ y i → pressure Z y ≤ pressure Z x) ∧
      2*((Z (up i x))^2 - Z (up i (up i x))) ≤ ((Z x)^2-Z (up i x))^2 := by
  have h : ∀ n, 0 < n → 0 < moment μ a n := by
    intro n hn
    let y := Function.update x i (⟨n,hn⟩ : ℕ+)
    have b := z y (fun j e => Function.update_of_ne e _ _)
    have u := p y
    rw [b,show y i = (⟨n,hn⟩ : ℕ+) from Function.update_self _ _ _] at u
    exact u
  have j := z x (SameBase.self _ _)
  constructor
  · intro y b l
    have v := normalized_log μ r h (n := (x i).val) (m := (y i).val) (x i).pos l
    rw [← j,← z y b] at v
    have w := volume_pos x
    have d := volume_pos y
    have a₁ := (x i).pos
    have a₂ := (y i).pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at v
    unfold pressure
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have g : (volume x:ℝ) * (y i).val = volume y * (x i).val := by exact_mod_cast b.volume_eq
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (x i).val)
    linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) (volume x)),
      congrArg (· * Real.log (Z x)) g]
  · rw [j,z _ (SameBase.up _ _),z _ (SameBase.twice _ _)]
    have v (s : Shape) : (up i s i).val = 2*(s i).val := by simp [up,PNat.mul_coe]
    rw [v,v,v]
    exact moment_step μ r (n := (x i).val) (x i).pos

end

end
end Theory.WilsonBootstrap
