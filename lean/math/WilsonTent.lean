import math.WilsonProbe
import math.WilsonVacuumAxes

/-!
# Test functions on the lattice

`tent M` is the piecewise linear function on ℤ with height M over the interval from 0 to 2M. The
weight ψ(v) = q(v₁) q(v₂) q(v₃) at time 0, with q = tent M, has the curl φ on the links in the
directions 1 and 2. The angles a are a multiple of φ, spread over the times |t| < T by the factor
1 - |t|/T. With M = 32 T² and the right multiple the theorem `data` gives

  T ∑ φ² ≤ (∑ ψ curl a)²   and   ∑ (curl a)² ≤ 4.

So the weighted sum changes little in one time step, at a bounded cost of the angles.
-/

set_option autoImplicit false

namespace Theory.WilsonTent
open Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonComb Theory.WilsonRough
open Theory.WilsonProbe (plane12)
open Theory.WilsonVacuum (plane_sum)
noncomputable section

/-! ## Tents on the integers -/

/-- The tent of height M over the interval from 0 to 2M. -/
def tent (M n : ℤ) : ℤ := max 0 (min n (2*M - n))

/-- The integers from -K to K. -/
abbrev seg (K : ℤ) : Finset ℤ := Finset.Icc (-K) K

theorem sum_few (I s : Finset ℤ) {f : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ n ∈ s, f n ≤ c)
    (z : ∀ n, n ∉ s → f n = 0) : ∑ n ∈ I, f n ≤ s.card * c := by
  classical
  calc ∑ n ∈ I, f n = ∑ n ∈ I.filter (· ∈ s), f n :=
        (Finset.sum_filter_of_ne fun n _ q => by_contra fun k => q (z n k)).symm
    _ ≤ ∑ _n ∈ I.filter (· ∈ s), c :=
        Finset.sum_le_sum fun n hn => h n (Finset.mem_filter.mp hn).2
    _ = (I.filter (· ∈ s)).card * c := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ s.card * c := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        exact_mod_cast Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2

theorem tent_out {M n : ℤ} (h : n ≤ 0 ∨ 2*M ≤ n) : tent M n = 0 := by
  unfold tent
  omega

theorem square_low {M K : ℤ} (h0 : 0 ≤ M) (h : M ≤ K) :
    (M:ℝ)^2 ≤ ∑ n ∈ seg K, (tent M n : ℝ)^2 := by
  have e : tent M M = M := by
    unfold tent
    omega
  have m : M ∈ seg K := Finset.mem_Icc.mpr ⟨by omega,h⟩
  have k := Finset.single_le_sum (f := fun n => (tent M n : ℝ)^2) (fun n _ => sq_nonneg _) m
  simpa only [e] using k

theorem slope_low {M K : ℤ} (h0 : 0 ≤ M) (h : M ≤ K) :
    (M:ℝ) ≤ ∑ n ∈ seg K, ((tent M n : ℝ) - tent M (n-1))^2 := by
  have s : Finset.Ioc 0 M ⊆ seg K := fun n hn => by
    have := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have a := Finset.sum_le_sum_of_subset_of_nonneg s
    (f := fun n => ((tent M n : ℝ) - tent M (n-1))^2) fun _ _ _ => sq_nonneg _
  have o : ∀ n ∈ Finset.Ioc 0 M, ((tent M n : ℝ) - tent M (n-1))^2 = 1 := fun n hn => by
    have := Finset.mem_Ioc.mp hn
    have e : tent M n - tent M (n-1) = 1 := by
      unfold tent
      omega
    have e' : (tent M n : ℝ) - tent M (n-1) = 1 := by exact_mod_cast e
    rw [e',one_pow]
  have b : ∑ n ∈ Finset.Ioc 0 M, ((tent M n : ℝ) - tent M (n-1))^2 = M := by
    rw [Finset.sum_congr rfl o,Finset.sum_const,Int.card_Ioc,nsmul_eq_mul,mul_one,sub_zero]
    exact_mod_cast Int.toNat_of_nonneg h0
  linarith only [a,b]

theorem slope_high {M : ℤ} (h0 : 0 ≤ M) (I : Finset ℤ) :
    ∑ n ∈ I, ((tent M n : ℝ) - tent M (n+1))^2 ≤ 2*M := by
  refine (sum_few I (Finset.Ico 0 (2*M)) zero_le_one (fun n _ => ?_) fun n hn => ?_).trans_eq ?_
  · have a : tent M n - tent M (n+1) ≤ 1 := by
      unfold tent
      omega
    have b : -1 ≤ tent M n - tent M (n+1) := by
      unfold tent
      omega
    have a' : (tent M n : ℝ) - tent M (n+1) ≤ 1 := by exact_mod_cast a
    have b' : -1 ≤ (tent M n : ℝ) - tent M (n+1) := by exact_mod_cast b
    nlinarith only [a',b']
  · have : ¬(0 ≤ n ∧ n < 2*M) := fun k => hn (Finset.mem_Ico.mpr k)
    have e : tent M n = tent M (n+1) := by
      unfold tent
      omega
    rw [e,sub_self,zero_pow two_ne_zero]
  rw [Int.card_Ico,mul_one,sub_zero]
  exact_mod_cast Int.toNat_of_nonneg (by omega)

theorem bend_high {M : ℤ} (h0 : 0 ≤ M) (I : Finset ℤ) :
    ∑ n ∈ I, ((tent M (n+1) : ℝ) - tent M n - (tent M n - tent M (n-1)))^2 ≤ 12 := by
  refine (sum_few I {0,M,2*M} (c := 4) (by norm_num) (fun n _ => ?_) fun n hn => ?_).trans ?_
  · have a : tent M (n+1) - tent M n - (tent M n - tent M (n-1)) ≤ 2 := by
      unfold tent
      omega
    have b : -2 ≤ tent M (n+1) - tent M n - (tent M n - tent M (n-1)) := by
      unfold tent
      omega
    have a' : (tent M (n+1) : ℝ) - tent M n - (tent M n - tent M (n-1)) ≤ 2 := by exact_mod_cast a
    have b' : -2 ≤ (tent M (n+1) : ℝ) - tent M n - (tent M n - tent M (n-1)) := by
      exact_mod_cast b
    nlinarith only [a',b']
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have e : tent M (n+1) - tent M n - (tent M n - tent M (n-1)) = 0 := by
      unfold tent
      omega
    have e' : (tent M (n+1) : ℝ) - tent M n - (tent M n - tent M (n-1)) = 0 := by exact_mod_cast e
    rw [e',zero_pow two_ne_zero]
  have c : (({0,M,2*M} : Finset ℤ).card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
  linarith only [c]

/-- The factor 1 - |t|/T for |t| < T, and 0 at all other times. -/
def rise (T t : ℤ) : ℝ := (tent T (t+T) : ℝ) / T

theorem rise_zero {T : ℤ} (hT : 0 < T) : rise T 0 = 1 := by
  have e : tent T (0+T) = T := by
    unfold tent
    omega
  rw [rise,e,div_self (Int.cast_ne_zero.mpr hT.ne')]

theorem rise_out {T t : ℤ} (h : t ≤ -T ∨ T ≤ t) : rise T t = 0 := by
  rw [rise,tent_out (by omega),Int.cast_zero,zero_div]

theorem rise_square {T : ℤ} (hT : 0 < T) (I : Finset ℤ) : ∑ t ∈ I, rise T t^2 ≤ 2*T := by
  have p : (0:ℝ) < T := Int.cast_pos.mpr hT
  refine (sum_few I (Finset.Ico (-T) T) zero_le_one (fun t _ => ?_) fun t ht => ?_).trans_eq ?_
  · have a : tent T (t+T) ≤ T := by
      unfold tent
      omega
    have b : 0 ≤ tent T (t+T) := by
      unfold tent
      omega
    have a' : rise T t ≤ 1 := (div_le_one p).mpr (by exact_mod_cast a)
    have b' : 0 ≤ rise T t := div_nonneg (by exact_mod_cast b) p.le
    nlinarith only [a',b']
  · have : ¬(-T ≤ t ∧ t < T) := fun k => ht (Finset.mem_Ico.mpr k)
    rw [rise_out (by omega),zero_pow two_ne_zero]
  rw [Int.card_Ico,mul_one]
  have e : ((T - -T).toNat : ℤ) = 2*T := by omega
  exact_mod_cast e

theorem rise_slope {T : ℤ} (hT : 0 < T) (I : Finset ℤ) :
    T * ∑ t ∈ I, (rise T (t+1) - rise T t)^2 ≤ 2 := by
  have p : (0:ℝ) < T := Int.cast_pos.mpr hT
  have k := sum_few I (Finset.Ico (-T) T) (f := fun t => (rise T (t+1) - rise T t)^2)
    (c := (1/T)^2) (sq_nonneg _) (fun t _ => ?_) fun t ht => ?_
  · have e : ((T - -T).toNat : ℤ) = 2*T := by omega
    have e' : ((T - -T).toNat : ℝ) = 2*T := by exact_mod_cast e
    rw [Int.card_Ico,e'] at k
    calc T * ∑ t ∈ I, (rise T (t+1) - rise T t)^2 ≤ T * (2*T*(1/T)^2) :=
          mul_le_mul_of_nonneg_left k p.le
      _ = 2 := by field_simp
  · have a : tent T (t+1+T) - tent T (t+T) ≤ 1 := by
      unfold tent
      omega
    have b : -1 ≤ tent T (t+1+T) - tent T (t+T) := by
      unfold tent
      omega
    have a' : (tent T (t+1+T) : ℝ) - tent T (t+T) ≤ 1 := by exact_mod_cast a
    have b' : -1 ≤ (tent T (t+1+T) : ℝ) - tent T (t+T) := by exact_mod_cast b
    rw [rise,rise,← sub_div,div_pow,div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith only [a',b']
  · have : ¬(-T ≤ t ∧ t < T) := fun k => ht (Finset.mem_Ico.mpr k)
    rw [rise_out (by omega),rise_out (by omega),sub_self,zero_pow two_ne_zero]

/-! ## Sums over a cube -/

/-- The sites with all coordinates between -K and K. -/
def cube (K : ℤ) : Finset (Axis → ℤ) := Fintype.piFinset fun _ => seg K

theorem mem_cube {K : ℤ} {v : Axis → ℤ} : v ∈ cube K ↔ ∀ k, -K ≤ v k ∧ v k ≤ K := by
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]

theorem four {p : Axis → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (k : Axis) : p k := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem cube_sum (K : ℤ) (f₀ f₁ f₂ f₃ : ℤ → ℝ) :
    ∑ v ∈ cube K, f₀ (v 0) * f₁ (v 1) * f₂ (v 2) * f₃ (v 3) =
      (∑ n ∈ seg K, f₀ n) * (∑ n ∈ seg K, f₁ n) * (∑ n ∈ seg K, f₂ n) * ∑ n ∈ seg K, f₃ n := by
  have h := Finset.prod_univ_sum (fun _ : Fin 4 => seg K) fun k n => (![f₀,f₁,f₂,f₃] k) n
  refine Eq.trans ?_ (h.symm.trans (Fin.prod_univ_four _))
  exact Finset.sum_congr rfl fun v _ =>
    (Fin.prod_univ_four fun k : Fin 4 => (![f₀,f₁,f₂,f₃] k) (v k)).symm

/-- A sum of a function with finite support does not change under a translation. -/
theorem slide {A : Type} [AddCommMonoid A] (F : (Axis → ℤ) → A) {s : Finset (Axis → ℤ)}
    (u : Axis → ℤ) (h1 : ∀ v, F (v+u) ≠ 0 → v ∈ s) (h2 : ∀ v, F v ≠ 0 → v ∈ s) :
    ∑ v ∈ s, F (v+u) = ∑ v ∈ s, F v := by
  rw [← finsum_eq_sum_of_support_subset (fun v => F (v+u)) (s := s) fun v hv => h1 v hv,
    ← finsum_eq_sum_of_support_subset F (s := s) fun v hv => h2 v hv]
  exact finsum_comp_equiv (Equiv.addRight u) (f := F)

/-! ## The weight and its curl -/

/-- The profile which is 1 at time 0 and 0 at all other times. -/
def now (t : ℤ) : ℝ := if t = 0 then 1 else 0

/-- The weight of a plaquette. -/
def bump (q : ℤ → ℝ) (v : Axis → ℤ) : ℝ := now (v 0) * q (v 1) * q (v 2) * q (v 3)

/-- The curl of the weight, with the time profile h in place of `now`. -/
def form (h q : ℤ → ℝ) (e : Cell) : ℝ :=
  if e.2 = 1 then h (e.1 0) * q (e.1 1) * (q (e.1 2) - q (e.1 2 - 1)) * q (e.1 3)
  else if e.2 = 2 then h (e.1 0) * (q (e.1 1 - 1) - q (e.1 1)) * q (e.1 2) * q (e.1 3) else 0

/-- The sites of the cube at time 0. -/
def slice (K : ℤ) : Finset (Axis → ℤ) := (cube K).filter fun v => v 0 = 0

theorem mem_slice {K : ℤ} {v : Axis → ℤ} (h0 : v 0 = 0) (hK : 0 ≤ K) (h1 : 0 ≤ v 1 ∧ v 1 ≤ K)
    (h2 : 0 ≤ v 2 ∧ v 2 ≤ K) (h3 : 0 ≤ v 3 ∧ v 3 ≤ K) : v ∈ slice K :=
  Finset.mem_filter.mpr ⟨mem_cube.mpr (four (by omega) (by omega) (by omega) (by omega)),h0⟩

section
variable {q : ℤ → ℝ} {K : ℤ} (hK : 0 ≤ K) (hq : ∀ n, q n ≠ 0 → 0 < n ∧ n < K)

theorem now_ne {t : ℤ} (h : now t ≠ 0) : t = 0 := by
  by_contra k
  exact h (ite_eq_right k)

include hq in
theorem bump_in {v : Axis → ℤ} (h : bump q v ≠ 0) : v 0 = 0 ∧ (0 < v 1 ∧ v 1 < K) ∧
    (0 < v 2 ∧ v 2 < K) ∧ (0 < v 3 ∧ v 3 < K) := by
  unfold bump at h
  exact ⟨now_ne (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))),
    hq _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))),
    hq _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)),hq _ (right_ne_zero_of_mul h)⟩

theorem form_one (v : Axis → ℤ) : form now q (v,1) = bump q v - bump q (v - unit 2) := by
  simp [form,bump,unit]
  ring

theorem form_two (v : Axis → ℤ) : form now q (v,2) = bump q (v - unit 1) - bump q v := by
  simp [form,bump,unit]
  ring

include hK hq in
/-- **Summation by parts.** -/
theorem parts {A : Type} [AddCommGroup A] [Module ℝ A] (δ : Cell → A) :
    ∑ v ∈ slice K, bump q v • curl δ (v,plane12) =
      ∑ e ∈ slice K ×ˢ ({1,2} : Finset Axis), form now q e • δ e := by
  have k1 := slide (fun v => bump q (v - unit 1) • δ (v,2)) (s := slice K) (unit 1) (fun v h => by
      rw [add_sub_cancel_right] at h
      obtain ⟨a,b,c,d⟩ := bump_in hq (left_ne_zero_of_smul h)
      exact mem_slice a hK (by omega) (by omega) (by omega)) fun v h => by
      obtain ⟨a,b,c,d⟩ := bump_in hq (left_ne_zero_of_smul h)
      simp [unit] at a b c d
      exact mem_slice a hK (by omega) (by omega) (by omega)
  have k2 := slide (fun v => bump q (v - unit 2) • δ (v,1)) (s := slice K) (unit 2) (fun v h => by
      rw [add_sub_cancel_right] at h
      obtain ⟨a,b,c,d⟩ := bump_in hq (left_ne_zero_of_smul h)
      exact mem_slice a hK (by omega) (by omega) (by omega)) fun v h => by
      obtain ⟨a,b,c,d⟩ := bump_in hq (left_ne_zero_of_smul h)
      simp [unit] at a b c d
      exact mem_slice a hK (by omega) (by omega) (by omega)
  simp only [add_sub_cancel_right] at k1 k2
  have l : ∑ v ∈ slice K, bump q v • curl δ (v,plane12) =
      ∑ v ∈ slice K, bump q v • δ (v,1) + ∑ v ∈ slice K, bump q v • δ (v + unit 1,2) -
        ∑ v ∈ slice K, bump q v • δ (v + unit 2,1) - ∑ v ∈ slice K, bump q v • δ (v,2) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← smul_add,← smul_sub,← smul_sub]
    rfl
  have two : (1 : Axis) ≠ 2 := by decide
  rw [l,k1,k2,Finset.sum_product,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_pair two,form_one,form_two,sub_smul,sub_smul]
  abel

/-- A sum of squares along one axis. -/
def mass (K : ℤ) (f : ℤ → ℝ) : ℝ := ∑ n ∈ seg K, f n^2

theorem mass_nonneg (K : ℤ) (f : ℤ → ℝ) : 0 ≤ mass K f := Finset.sum_nonneg fun _ _ => sq_nonneg _

include hK in
theorem mass_now : mass K now = 1 := by
  have m : (0:ℤ) ∈ seg K := Finset.mem_Icc.mpr ⟨by omega,hK⟩
  rw [mass,Finset.sum_eq_single_of_mem 0 m fun n _ h => by
    rw [now,ite_eq_right h,zero_pow two_ne_zero],now,ite_eq_left rfl,one_pow]

include hK in
/-- The sum of the squares of the curl. -/
theorem form_square : ∑ e ∈ slice K ×ˢ ({1,2} : Finset Axis), form now q e^2 =
    2 * mass K q^2 * mass K fun n => q n - q (n-1) := by
  have two : (1 : Axis) ≠ 2 := by decide
  rw [Finset.sum_product]
  have e : ∑ v ∈ slice K, ∑ i ∈ ({1,2} : Finset Axis), form now q (v,i)^2 =
      ∑ v ∈ cube K, (now (v 0)^2 * q (v 1)^2 * (q (v 2) - q (v 2 - 1))^2 * q (v 3)^2 +
        now (v 0)^2 * (q (v 1) - q (v 1 - 1))^2 * q (v 2)^2 * q (v 3)^2) := by
    rw [slice,Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [Finset.sum_pair two]
      simp only [form,ite_eq_left,ite_eq_right two.symm]
      ring
    simp only [now,ite_eq_right h]
    ring
  rw [e,Finset.sum_add_distrib,
    cube_sum K (fun t => now t^2) (fun n => q n^2) (fun n => (q n - q (n-1))^2) (fun n => q n^2),
    cube_sum K (fun t => now t^2) (fun n => (q n - q (n-1))^2) (fun n => q n^2) (fun n => q n^2)]
  have o := mass_now hK
  unfold mass at o ⊢
  rw [o]
  ring

include hK hq in
theorem form_pair (h : ℤ → ℝ) : ∑ v ∈ slice K, bump q v * curl (form h q) (v,plane12) =
    h 0 * ∑ e ∈ slice K ×ˢ ({1,2} : Finset Axis), form now q e^2 := by
  have p := parts hK hq (form h q)
  simp only [smul_eq_mul] at p
  rw [p,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have z : e.1 0 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
  have o : now 0 = 1 := ite_eq_left rfl
  simp only [form,z,o]
  split_ifs <;> ring

/-- The curl of the angles in the six planes at one site. -/
theorem curl_point (h q : ℤ → ℝ) (v : Axis → ℤ) : ∑ p : Plane, curl (form h q) (v,p)^2 ≤
    (h (v 0 + 1) - h (v 0))^2 * q (v 1)^2 * (q (v 2) - q (v 2 - 1))^2 * q (v 3)^2 +
    (h (v 0 + 1) - h (v 0))^2 * (q (v 1) - q (v 1 - 1))^2 * q (v 2)^2 * q (v 3)^2 +
    2 * (h (v 0)^2 * q (v 1)^2 * (q (v 2 + 1) - q (v 2) - (q (v 2) - q (v 2 - 1)))^2 *
      q (v 3)^2) +
    2 * (h (v 0)^2 * (q (v 1 + 1) - q (v 1) - (q (v 1) - q (v 1 - 1)))^2 * q (v 2)^2 *
      q (v 3)^2) +
    h (v 0)^2 * q (v 1)^2 * (q (v 2) - q (v 2 - 1))^2 * (q (v 3) - q (v 3 + 1))^2 +
    h (v 0)^2 * (q (v 1) - q (v 1 - 1))^2 * q (v 2)^2 * (q (v 3) - q (v 3 + 1))^2 := by
  let a := form h q
  have s := plane_sum fun i j => (a (v,i) + a (v + unit i,j) - a (v + unit j,i) - a (v,j))^2
  have e : ∑ p : Plane, curl (form h q) (v,p)^2 = ∑ p : Plane, (a (v,p.val.1) +
      a (v + unit p.val.1,p.val.2) - a (v + unit p.val.2,p.val.1) - a (v,p.val.2))^2 := rfl
  have t01 : (a (v,0) + a (v + unit 0,1) - a (v + unit 1,0) - a (v,1))^2 =
      (h (v 0 + 1) - h (v 0))^2 * q (v 1)^2 * (q (v 2) - q (v 2 - 1))^2 * q (v 3)^2 := by
    simp [a,form,unit]
    ring
  have t02 : (a (v,0) + a (v + unit 0,2) - a (v + unit 2,0) - a (v,2))^2 =
      (h (v 0 + 1) - h (v 0))^2 * (q (v 1) - q (v 1 - 1))^2 * q (v 2)^2 * q (v 3)^2 := by
    simp [a,form,unit]
    ring
  have t03 : (a (v,0) + a (v + unit 0,3) - a (v + unit 3,0) - a (v,3))^2 = 0 := by
    simp [a,form]
  have t12 : (a (v,1) + a (v + unit 1,2) - a (v + unit 2,1) - a (v,2))^2 =
      (h (v 0) * q (v 1) * (q (v 2 + 1) - q (v 2) - (q (v 2) - q (v 2 - 1))) * q (v 3) +
        h (v 0) * (q (v 1 + 1) - q (v 1) - (q (v 1) - q (v 1 - 1))) * q (v 2) * q (v 3))^2 := by
    simp [a,form,unit]
    ring
  have t13 : (a (v,1) + a (v + unit 1,3) - a (v + unit 3,1) - a (v,3))^2 =
      h (v 0)^2 * q (v 1)^2 * (q (v 2) - q (v 2 - 1))^2 * (q (v 3) - q (v 3 + 1))^2 := by
    simp [a,form,unit]
    ring
  have t23 : (a (v,2) + a (v + unit 2,3) - a (v + unit 3,2) - a (v,3))^2 =
      h (v 0)^2 * (q (v 1) - q (v 1 - 1))^2 * q (v 2)^2 * (q (v 3) - q (v 3 + 1))^2 := by
    simp [a,form,unit]
    ring
  rw [e,s,t01,t02,t03,t12,t13,t23]
  have two (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith only [sq_nonneg (x-y)]
  have w := two (h (v 0) * q (v 1) * (q (v 2 + 1) - q (v 2) - (q (v 2) - q (v 2 - 1))) * q (v 3))
    (h (v 0) * (q (v 1 + 1) - q (v 1) - (q (v 1) - q (v 1 - 1))) * q (v 2) * q (v 3))
  simp only [mul_pow] at w
  linarith only [w]

/-- The cost of the angles in terms of sums along the axes. -/
theorem curl_square (h q : ℤ → ℝ) (K : ℤ) :
    ∑ p ∈ cube K ×ˢ (Finset.univ : Finset Plane), curl (form h q) p^2 ≤
      2 * (mass K (fun t => h (t+1) - h t) * mass K q^2 * mass K fun n => q n - q (n-1)) +
      4 * (mass K h * mass K q^2 * mass K fun n => q (n+1) - q n - (q n - q (n-1))) +
      2 * (mass K h * mass K q * (mass K fun n => q n - q (n-1)) *
        mass K fun n => q n - q (n+1)) := by
  rw [Finset.sum_product]
  refine (Finset.sum_le_sum fun v _ => curl_point h q v).trans_eq ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [cube_sum K (fun t => (h (t+1) - h t)^2) (fun n => q n^2) (fun n => (q n - q (n-1))^2)
      (fun n => q n^2),
    cube_sum K (fun t => (h (t+1) - h t)^2) (fun n => (q n - q (n-1))^2) (fun n => q n^2)
      (fun n => q n^2),
    cube_sum K (fun t => h t^2) (fun n => q n^2) (fun n => (q (n+1) - q n - (q n - q (n-1)))^2)
      (fun n => q n^2),
    cube_sum K (fun t => h t^2) (fun n => (q (n+1) - q n - (q n - q (n-1)))^2) (fun n => q n^2)
      (fun n => q n^2),
    cube_sum K (fun t => h t^2) (fun n => q n^2) (fun n => (q n - q (n-1))^2)
      (fun n => (q n - q (n+1))^2),
    cube_sum K (fun t => h t^2) (fun n => (q n - q (n-1))^2) (fun n => q n^2)
      (fun n => (q n - q (n+1))^2)]
  unfold mass
  ring

end

/-! ## The choice of the sizes -/

/-- **Test functions.** The weighted sum of plaquettes with weights ψ changes little in one time
step, while the angles a move it by a fixed amount at a bounded cost. -/
theorem data (T : ℕ) (hT : 0 < T) : ∃ (W : Finset (Axis → ℤ)) (ψ : (Axis → ℤ) → ℝ)
    (E : Finset Cell) (φ : Cell → ℝ) (S : Finset Cell) (a : Cell → ℝ)
    (B : Finset ((Axis → ℤ) × Plane)),
    (∀ v ∈ W, v 0 = 0) ∧ (∀ e ∈ E, Base e) ∧ (∀ e, φ e ≠ 0 → e ∈ E) ∧
    (∀ (A : Type) [AddCommGroup A] [Module ℝ A] (δ : Cell → A),
      ∑ v ∈ W, ψ v • curl δ (v,plane12) = ∑ e ∈ E, φ e • δ e) ∧
    (∀ e ∈ S, ¬Tree e) ∧ (∀ e ∉ S, a e = 0) ∧ (∀ e ∈ S, around unit e ⊆ B) ∧
    0 < ∑ v ∈ W, ψ v * curl a (v,plane12) ∧
    T * ∑ e ∈ E, φ e^2 ≤ (∑ v ∈ W, ψ v * curl a (v,plane12))^2 ∧
    ∑ p ∈ B, curl a p^2 ≤ 4 := by
  obtain ⟨M,hM⟩ : ∃ M : ℤ, M = 32 * (T:ℤ)^2 := ⟨_,rfl⟩
  have T1 : (1:ℤ) ≤ T := by exact_mod_cast hT
  have M1 : 1 ≤ M := by nlinarith only [T1,hM]
  obtain ⟨K,hKd⟩ : ∃ K : ℤ, K = 2*M + T + 2 := ⟨_,rfl⟩
  have hK : 0 ≤ K := by omega
  let q (n : ℤ) : ℝ := tent M n
  have hq' (n : ℤ) (h : q n ≠ 0) : 0 < n ∧ n < 2*M := by
    by_contra k
    exact h (by simp only [q]; rw [tent_out (by omega),Int.cast_zero])
  have hq (n : ℤ) (h : q n ≠ 0) : 0 < n ∧ n < K := by
    have := hq' n h
    omega
  have hd (n : ℤ) (h : q n ≠ 0 ∨ q (n-1) ≠ 0) : 0 < n ∧ n ≤ 2*M := by
    rcases h with h | h
    · have := hq' _ h
      omega
    have := hq' _ h
    omega
  -- the sums along the axes
  set Q := mass K q with hQ
  set D := mass K (fun n => q n - q (n-1)) with hD
  have q1 : (M:ℝ)^2 ≤ Q := square_low (by omega) (by omega)
  have d1 : (M:ℝ) ≤ D := slope_low (by omega) (by omega)
  have u1 : mass K (fun n => q n - q (n+1)) ≤ 2*M := slope_high (by omega) _
  have c1 : mass K (fun n => q (n+1) - q n - (q n - q (n-1))) ≤ 12 := bend_high (by omega) _
  have r1 : mass K (rise T) ≤ 2*(T:ℤ) := rise_square (by omega) _
  have r2 : ((T:ℤ):ℝ) * mass K (fun t => rise T (t+1) - rise T t) ≤ 2 := rise_slope (by omega) _
  have Tr : ((T:ℤ):ℝ) = T := by norm_cast
  rw [Tr] at r1 r2
  have T0 : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have Mr : (M:ℝ) = 32 * (T:ℝ)^2 := by
    rw [hM]
    push_cast
    ring
  have M0 : (0:ℝ) < M := by
    rw [Mr]
    positivity
  have Q0 : 0 < Q := (pow_pos M0 2).trans_le q1
  have D0 : 0 < D := M0.trans_le d1
  set P := 2 * Q^2 * D with hP
  have P0 : 0 < P := by positivity
  set l := √(T/P) with hl
  have l0 : 0 < l := Real.sqrt_pos.mpr (div_pos T0 P0)
  have l2 : l^2 = T/P := Real.sq_sqrt (div_pos T0 P0).le
  let h (t : ℤ) : ℝ := l * rise T t
  have h0 : h 0 = l := by
    simp only [h]
    rw [rise_zero (by omega),mul_one]
  have square : ∑ e ∈ slice K ×ˢ ({1,2} : Finset Axis), form now q e^2 = P := form_square hK
  have pair : ∑ v ∈ slice K, bump q v * curl (form h q) (v,plane12) = l * P := by
    rw [form_pair hK hq,square,h0]
  have two : (1 : Axis) ≠ 2 := by decide
  have one0 : (1 : Axis) ≠ 0 := by decide
  have two0 : (2 : Axis) ≠ 0 := by decide
  have three1 : (1 : Axis) ≠ 3 := by decide
  have three2 : (2 : Axis) ≠ 3 := by decide
  have form_ne {f : ℤ → ℝ} {e : Cell} (n : form f q e ≠ 0) : (e.2 = 1 ∨ e.2 = 2) ∧
      f (e.1 0) ≠ 0 ∧ (0 < e.1 1 ∧ e.1 1 ≤ 2*M) ∧ (0 < e.1 2 ∧ e.1 2 ≤ 2*M) ∧
        (0 < e.1 3 ∧ e.1 3 ≤ 2*M) := by
    have diff {x y : ℝ} (k : x - y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! w
      exact k (by rw [w.1,w.2,sub_zero])
    unfold form at n
    split_ifs at n with i j
    · have a3 := hq' _ (right_ne_zero_of_mul n)
      have a2 := hd _ (diff (right_ne_zero_of_mul (left_ne_zero_of_mul n)))
      have a1 := hq' _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul n)))
      exact ⟨Or.inl i,left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul n)),
        by omega,a2,by omega⟩
    · have a3 := hq' _ (right_ne_zero_of_mul n)
      have a2 := hq' _ (right_ne_zero_of_mul (left_ne_zero_of_mul n))
      have a1 := hd _ (diff (right_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul n)))).symm
      exact ⟨Or.inr j,left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul n)),a1,
        by omega,by omega⟩
    exact absurd rfl n
  refine ⟨slice K,bump q,slice K ×ˢ {1,2},form now q,
    (cube (K-1) ×ˢ ({1,2} : Finset Axis)).filter (fun e => e.1 3 ≠ 0),form h q,
    cube K ×ˢ Finset.univ,fun v hv => (Finset.mem_filter.mp hv).2,fun e he => ?_,fun e n => ?_,
    fun A _ _ δ => parts hK hq δ,fun e he => ?_,fun e he => ?_,fun e he p hp => ?_,?_,?_,?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_product.mp he
    refine ⟨(Finset.mem_filter.mp a).2,?_⟩
    rcases Finset.mem_insert.mp b with b | b
    · rwa [b]
    rwa [Finset.mem_singleton.mp b]
  · obtain ⟨a,b,c,d,f⟩ := form_ne n
    exact Finset.mem_product.mpr ⟨mem_slice (now_ne b) hK (by omega) (by omega) (by omega),
      by simpa only [Finset.mem_insert,Finset.mem_singleton] using a⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp he
    have c := (Finset.mem_product.mp a).2
    simp only [Finset.mem_insert,Finset.mem_singleton] at c
    rintro (t | t | t | t)
    · rcases c with c | c <;> rw [c] at t
      · exact one0 t
      exact two0 t
    · rcases c with c | c <;> rw [c] at t
      · exact three1 t.1
      exact three2 t.1
    · exact b t.2.2
    exact b t.2.2.1
  · by_contra n
    obtain ⟨a,b,c,d,f⟩ := form_ne n
    have t : -(T:ℤ) < e.1 0 ∧ e.1 0 < T := by
      by_contra k
      refine b ?_
      simp only [h]
      rw [rise_out (by omega),mul_zero]
    refine he (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_cube.mpr
      (four (by omega) (by omega) (by omega) (by omega)),?_⟩,by omega⟩)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using a
  · have a := mem_cube.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have b := (mem_around unit e p).mp hp
    have c : (p.1,p.2.val.1) ∈ (grid unit).links p := by simp [Sides.links,grid]
    refine Finset.mem_product.mpr ⟨mem_cube.mpr fun k => ?_,Finset.mem_univ _⟩
    have d := links_close p b c k
    have f := a k
    dsimp only at d
    omega
  · rw [pair]
    positivity
  · rw [square,pair,mul_pow,l2]
    refine le_of_eq ?_
    field_simp
  -- the cost of the angles
  refine (curl_square h q K).trans ?_
  have m1 : mass K h = l^2 * mass K (rise T) := by
    simp only [mass,h,mul_pow,Finset.mul_sum]
  have m2 : mass K (fun t => h (t+1) - h t) = l^2 * mass K fun t => rise T (t+1) - rise T t := by
    simp only [mass,h,← mul_sub,mul_pow,Finset.mul_sum]
  rw [← hQ,← hD,m1,m2,l2]
  set R := mass K (rise T)
  set R' := mass K fun t => rise T (t+1) - rise T t
  set U := mass K fun n => q n - q (n+1)
  set C := mass K fun n => q (n+1) - q n - (q n - q (n-1))
  have R0 : 0 ≤ R := mass_nonneg _ _
  have U0 : 0 ≤ U := mass_nonneg _ _
  have C0 : 0 ≤ C := mass_nonneg _ _
  have f1 : 2 * (T * R') * (Q^2 * D) ≤ 4 * (Q^2 * D) := by
    have := mul_le_mul_of_nonneg_right r2 (by positivity : 0 ≤ Q^2 * D)
    linarith only [this]
  have f2 : 4 * T * R * C * Q^2 ≤ 3 * (Q^2 * D) := by
    have a : R * C ≤ 2*T*12 := mul_le_mul r1 c1 C0 (by positivity)
    have b : 4 * T * (R * C) ≤ 3 * D := by
      have := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 4*T)
      have e : 4*(T:ℝ)*(2*T*12) = 3*M := by
        rw [Mr]
        ring
      linarith only [this,e,d1]
    have := mul_le_mul_of_nonneg_right b (sq_nonneg Q)
    linarith only [this]
  have f3 : 2 * T * R * Q * D * U ≤ Q^2 * D := by
    have a : R * U ≤ 2*T*(2*M) := mul_le_mul r1 u1 U0 (by positivity)
    have b : 2 * T * (R * U) ≤ Q := by
      have := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2*T)
      have e : 4*(2*(T:ℝ)*(2*T*(2*M))) = M^2 := by
        rw [Mr]
        ring
      have f : 0 ≤ 2*(T:ℝ)*(2*T*(2*M)) := by positivity
      linarith only [this,e,q1,f]
    have := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ Q * D)
    linarith only [this]
  have total : 2 * (T/P * R' * Q^2 * D) + 4 * (T/P * R * Q^2 * C) + 2 * (T/P * R * Q * D * U) =
      (2 * (T * R') * (Q^2 * D) + 4 * T * R * C * Q^2 + 2 * T * R * Q * D * U) / P := by
    ring
  rw [total,div_le_iff₀ P0,hP]
  have w : 0 ≤ Q^2 * D := by positivity
  linarith only [f1,f2,f3,w]

end
end Theory.WilsonTent
