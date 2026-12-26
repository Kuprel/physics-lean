import math.BosonDisplacement

/-!
# The natural Hamiltonian domain and its displacement invariance
-/
namespace Theory.FiniteBosons
open Complex DiagonalEnergy Filter
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] {E : ι → ℝ}

def level (E : ι → ℝ) (n : Counts ι) : ℝ := ∑ i, E i * n i
abbrev free (E : ι → ℝ) := energy (level E)

theorem level_bound (he : ∀ i, 0 < E i) (n : Counts ι) (i : ι) :
    E i * n i ≤ level E n := by
  exact Finset.single_le_sum (f := fun j => E j * (n j:ℝ))
    (fun j _ => mul_nonneg (he j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)

theorem level_nonneg (he : ∀ i, 0 < E i) (n : Counts ι) : 0 ≤ level E n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (he i).le (Nat.cast_nonneg _)

theorem counted (he : ∀ i, 0 < E i) {x : Fock ι} (h : x ∈ (free E).domain) (i : ι) :
    Memℓp (fun n : Counts ι => (n i:ℂ) * x n) 2 := by
  have h' := (lp.memℓp (free E ⟨x,h⟩)).const_smul ((E i : ℂ)⁻¹)
  refine h'.mono' ?_
  intro n
  change ‖(n i:ℂ) * x n‖ ≤ ‖(E i:ℂ)⁻¹ * ((level E n : ℂ) * x n)‖
  rw [norm_mul,← mul_assoc,norm_mul,norm_mul,norm_inv,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (he i),abs_of_nonneg (level_nonneg he n),
    Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ (he i)).mpr (level_bound he n i))
    (norm_nonneg _)

omit [Fintype ι] in
theorem root_bound {x : Fock ι} (i : ι)
    (h : Memℓp (fun n : Counts ι => (n i:ℂ) * x n) 2) (r : Counts ι → ℕ)
    (hr : ∀ n, r n ≤ n i + 1) : Memℓp (fun n => root (r n) * x n) 2 := by
  refine (h.norm.add (lp.memℓp x).norm).mono ?_
  intro n
  change ‖root (r n) * x n‖ ≤ ‖(n i:ℂ) * x n‖ + ‖x n‖
  rw [root,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_natCast,← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by
    have h1 : (r n:ℝ) ≤ n i + 1 := by exact_mod_cast hr n
    nlinarith [Nat.cast_nonneg (α := ℝ) (n i)]⟩

variable [DecidableEq ι] {i : ι} {x y z : Fock ι}

omit [Fintype ι] in
theorem up_mem (i : ι) (x : Fock ι) (h : Memℓp (fun n : Counts ι => (n i:ℂ) * x n) 2) :
    Memℓp (up i x) 2 := by
  have hr := root_bound i h (fun n => n i+1) (fun _ => le_rfl)
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)] at hr ⊢
  refine ((inc_injective i).summable_iff ?_).mp ?_
  · intro n hn
    simp [up_zero _ _ hn]
  simpa only [Function.comp_def,up_inc] using! hr

omit [Fintype ι] in
theorem down_mem (i : ι) (x : Fock ι) (h : Memℓp (fun n : Counts ι => (n i:ℂ) * x n) 2) :
    Memℓp (down i x) 2 := by
  have hr := root_bound i h (fun n => n i) (fun _ => Nat.le_succ _)
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)] at hr ⊢
  simpa only [down,Function.comp_def,inc_self] using! hr.comp_injective (inc_injective i)

/-- Values of the two ladders and their composite on the shared domain. -/
structure Mode (i : ι) (x : Fock ι) where
  lower : Fock ι
  upper : Fock ι
  count : Fock ι
  low : Lowers i x lower
  high : Raises i x upper
  both : Raises i lower count

omit [Fintype ι] in
theorem Mode.coord (m : Mode i x) (n : Counts ι) : m.count n = n i * x n :=
  number m.low m.both n

omit [Fintype ι] in
theorem Mode.unique (m m' : Mode i x) : m = m' := by
  have l : m.lower = m'.lower := lp.ext (funext fun n => (m.low n).trans (m'.low n).symm)
  have r : m.upper = m'.upper := lp.ext (funext fun n => (m.high n).trans (m'.high n).symm)
  have c : m.count = m'.count := lp.ext (funext fun n => (m.coord n).trans (m'.coord n).symm)
  cases m; cases m'
  congr

def mode (he : ∀ i, 0 < E i) (h : x ∈ (free E).domain) (i : ι) : Mode i x where
  lower := ⟨_,down_mem i x (counted he h i)⟩
  upper := ⟨_,up_mem i x (counted he h i)⟩
  count := ⟨_,counted he h i⟩
  low _ := rfl
  high _ := rfl
  both := by
    intro n
    change (n i : ℂ) * x n = _
    by_cases hn : n ∈ Set.range (inc i)
    · obtain ⟨m,rfl⟩ := hn
      rw [up_inc,inc_self]
      change _ = root (m i+1) * (root (m i+1) * x (inc i m))
      rw [← mul_assoc,root_sq]
    rw [up_zero _ _ hn,(outside i n).mp hn,Nat.cast_zero,zero_mul]

abbrev Family (x : Fock ι) := ∀ i, Mode i x

theorem free_coord (E : ι → ℝ) (v : Family x) (n : Counts ι) :
    (∑ i, (E i:ℂ) • (v i).count) n = (level E n:ℂ) * x n := by
  rw [lp.coeFn_sum,Finset.sum_apply,level]
  push_cast
  simp only [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,Mode.coord,Finset.sum_mul,mul_assoc]

theorem Family.mem (v : Family x) (E : ι → ℝ) : x ∈ (free E).domain := by
  change Memℓp (fun n => (level E n:ℂ) * x n) 2
  simp_rw [← free_coord E v]
  exact (lp.memℓp (∑ i, (E i:ℂ) • (v i).count))

theorem domain_iff (he : ∀ i, 0 < E i) :
    x ∈ (free E).domain ↔ Nonempty (Family x) :=
  ⟨fun hx => ⟨mode he hx⟩,fun ⟨v⟩ => v.mem E⟩


theorem Raises.linear {w : Fock ι} (hy : Raises i x y) (hw : Raises i z w) (c : ℂ) :
    Raises i (x + c • z) (y + c • w) := by
  apply raises_iff.mpr
  intro a
  rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    raises_iff.mp hy,raises_iff.mp hw]
  ring

def Mode.displace (v : Mode i x) (a : ι → ℂ) : Mode i (W a x) where
  lower := W a (v.lower + a i • x)
  upper := W a (v.upper + conj (a i) • x)
  count := W a (v.count + a i • v.upper + conj (a i) • (v.lower + a i • x))
  low := v.low.displace a
  high := v.high.displace a
  both := (v.both.linear v.high (a i)).displace a

def Family.displace (v : Family x) (a : ι → ℂ) : Family (W a x) :=
  fun i => (v i).displace a

theorem preserves (he : ∀ i, 0 < E i) (a : ι → ℂ) :
    W a x ∈ (free E).domain ↔ x ∈ (free E).domain := by
  constructor
  · intro h
    have v : Family (W a x) := mode he h
    simpa only [cancel] using (v.displace (-a)).mem E
  · intro h
    have v : Family x := mode he h
    exact (v.displace a).mem E


end
end Theory.FiniteBosons
