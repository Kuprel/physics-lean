import Mathlib

/-!
# Rates of a symmetric operator on a semidefinite form

Let B be a symmetric bilinear form on V which is nonnegative on a subspace W, and let Z be a
B-symmetric operator which maps W into itself. For x in W the numbers B(Zⁿx,Zⁿx) are log-convex,
so any exponential bound at infinity holds already at the first step: if B(Zⁿx,Zⁿx) ≤ K c²ⁿ for
all large n, then B(Zx,Zx) ≤ c² B(x,x) (`Frame.rate`).

`Slow c x` is this growth condition. It makes sense for all x such that some power of Z maps x
into W. It is stable under sums (`Slow.add`), under limits (`Slow.limit`), and it does not see
vectors which are null for large powers (`Slow.congr`).
-/

set_option autoImplicit false

namespace Theory.WilsonFrames
open Filter Topology
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A symmetric form, nonnegative on W, and a symmetric operator which keeps W. -/
structure Frame (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (W : Submodule ℝ V) (Z : V →ₗ[ℝ] V) : Prop where
  symm : ∀ x y, B x y = B y x
  pos : ∀ x ∈ W, 0 ≤ B x x
  keep : ∀ x ∈ W, Z x ∈ W
  adj : ∀ x y, B (Z x) y = B x (Z y)

variable {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {W : Submodule ℝ V} {Z : V →ₗ[ℝ] V}

/-- Cauchy–Schwarz on the subspace where the form is nonnegative. -/
theorem schwarz {x y : V} (symm : B x y = B y x) (pos : ∀ x ∈ W, 0 ≤ B x x)
    (hx : x ∈ W) (hy : y ∈ W) : B x y ^ 2 ≤ B x x * B y y := by
  have h (t : ℝ) : 0 ≤ B y y * (t * t) + 2 * B x y * t + B x x := by
    have a := pos _ (W.add_mem hx (W.smul_mem t hy))
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      ← symm] at a
    linarith only [a]
  have d := discrim_le_zero h
  rw [discrim] at d
  linarith only [d]

namespace Frame
variable (h : Frame B W Z)
include h

theorem iterate_keep {x : V} (hx : x ∈ W) (n : ℕ) : (Z^n) x ∈ W := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact h.keep _ ih

theorem iterate_adj (n : ℕ) (x y : V) : B ((Z^n) x) y = B x ((Z^n) y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,h.adj,ih,← Module.End.mul_apply,← pow_succ,pow_succ']

/-- The square of the seminorm after n steps. -/
theorem double (n : ℕ) (x : V) : B ((Z^n) x) ((Z^n) x) = B x ((Z^(2*n)) x) := by
  rw [h.iterate_adj,← Module.End.mul_apply,← pow_add,two_mul]

theorem log_convex {x : V} (hx : x ∈ W) (n : ℕ) : B ((Z^(n+1)) x) ((Z^(n+1)) x) ^ 2 ≤
    B ((Z^n) x) ((Z^n) x) * B ((Z^(n+2)) x) ((Z^(n+2)) x) := by
  have a := schwarz (h.symm _ _) h.pos (h.iterate_keep hx n) (h.iterate_keep hx (n+2))
  have e : B ((Z^n) x) ((Z^(n+2)) x) = B ((Z^(n+1)) x) ((Z^(n+1)) x) := by
    rw [h.iterate_adj,h.iterate_adj,← Module.End.mul_apply,← Module.End.mul_apply,← pow_add,
      ← pow_add]
    congr 3
    omega
  rwa [e] at a

/-- **An exponential bound at infinity holds at the first step.** -/
theorem rate {x : V} (hx : x ∈ W) {c K : ℝ}
    (b : ∀ᶠ n in atTop, B ((Z^n) x) ((Z^n) x) ≤ K * c^(2*n)) : B (Z x) (Z x) ≤ c^2 * B x x := by
  let f (n : ℕ) : ℝ := B ((Z^n) x) ((Z^n) x)
  have f0 (n : ℕ) : 0 ≤ f n := h.pos _ (h.iterate_keep hx n)
  have lc (n : ℕ) : f (n+1)^2 ≤ f n * f (n+2) := h.log_convex hx n
  have e0 : f 0 = B x x := by simp [f]
  have e1 : f 1 = B (Z x) (Z x) := by simp [f]
  rw [← e0,← e1]
  by_contra! k
  have p1 : 0 < f 1 := (mul_nonneg (sq_nonneg c) (f0 0)).trans_lt k
  have p0 : 0 < f 0 := by
    refine (f0 0).lt_of_ne fun z => ?_
    have a := lc 0
    rw [← z,zero_mul,zero_add] at a
    nlinarith only [a,p1]
  -- the ratios of successive terms do not decrease
  let r := f 1 / f 0
  have r0 : 0 < r := div_pos p1 p0
  have hr : c^2 < r := (lt_div_iff₀ p0).mpr k
  have step (n : ℕ) : 0 < f n ∧ r * f n ≤ f (n+1) := by
    induction n with
    | zero => exact ⟨p0,(div_mul_cancel₀ _ p0.ne').le⟩
    | succ n ih =>
      obtain ⟨a,b⟩ := ih
      have q : 0 < f (n+1) := (mul_pos r0 a).trans_le b
      refine ⟨q,le_of_mul_le_mul_left ?_ a⟩
      calc f n * (r * f (n+1)) = (r * f n) * f (n+1) := by ring
        _ ≤ f (n+1) * f (n+1) := mul_le_mul_of_nonneg_right b q.le
        _ ≤ f n * f (n+1+1) := by rw [← sq]; exact lc n
  have grow (n : ℕ) : r^n * f 0 ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc r^(n+1) * f 0 = r * (r^n * f 0) := by ring
        _ ≤ r * f n := mul_le_mul_of_nonneg_left ih r0.le
        _ ≤ _ := (step n).2
  -- compare with the bound
  have t : Tendsto (fun n : ℕ => K * (c^2/r)^n) atTop (𝓝 (K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one r0).mpr hr)).const_mul K
  rw [mul_zero] at t
  obtain ⟨n,hn,hm⟩ := (b.and (t.eventually (gt_mem_nhds p0))).exists
  clear_value r
  have q : 0 < r^n := pow_pos r0 n
  have a := (grow n).trans hn
  rw [pow_mul] at a
  have m := mul_lt_mul_of_pos_left hm q
  rw [div_pow,mul_left_comm,mul_div_cancel₀ _ q.ne'] at m
  exact absurd a (not_le.mpr m)

end Frame

/-- The norm of Zⁿx grows at most like cⁿ. -/
def Slow (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (W : Submodule ℝ V) (Z : V →ₗ[ℝ] V) (c : ℝ) (x : V) : Prop :=
  (∃ I : ℕ, (Z^I) x ∈ W) ∧ ∃ K : ℝ, ∀ᶠ n in atTop, B ((Z^n) x) ((Z^n) x) ≤ K * c^(2*n)

variable {c : ℝ} {x y : V}

theorem Frame.eventually_mem (h : Frame B W Z) (hx : ∃ I : ℕ, (Z^I) x ∈ W) :
    ∀ᶠ n in atTop, (Z^n) x ∈ W := by
  obtain ⟨I,hI⟩ := hx
  filter_upwards [eventually_ge_atTop I] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,Module.End.mul_apply]
  exact h.iterate_keep hI k

theorem Frame.mem_add (h : Frame B W Z) (hx : ∃ I : ℕ, (Z^I) x ∈ W) (hy : ∃ I : ℕ, (Z^I) y ∈ W) :
    ∃ I : ℕ, (Z^I) (x+y) ∈ W := by
  obtain ⟨I,a,b⟩ := ((h.eventually_mem hx).and (h.eventually_mem hy)).exists
  exact ⟨I,by rw [map_add]; exact W.add_mem a b⟩

theorem Slow.zero : Slow B W Z c 0 :=
  ⟨⟨0,by simp⟩,0,Eventually.of_forall fun n => by simp⟩

theorem Slow.smul (s : Slow B W Z c x) (t : ℝ) : Slow B W Z c (t • x) := by
  obtain ⟨⟨I,hI⟩,K,hK⟩ := s
  refine ⟨⟨I,by rw [map_smul]; exact W.smul_mem t hI⟩,t^2*K,?_⟩
  filter_upwards [hK] with n hn
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  calc t * (t * B ((Z^n) x) ((Z^n) x)) = t^2 * B ((Z^n) x) ((Z^n) x) := by ring
    _ ≤ t^2 * (K * c^(2*n)) := mul_le_mul_of_nonneg_left hn (sq_nonneg t)
    _ = _ := by ring

theorem Slow.add (h : Frame B W Z) (s : Slow B W Z c x) (t : Slow B W Z c y) :
    Slow B W Z c (x+y) := by
  obtain ⟨a,K,hK⟩ := s
  obtain ⟨b,J,hJ⟩ := t
  refine ⟨h.mem_add a b,2*K+2*J,?_⟩
  filter_upwards [hK,hJ,h.eventually_mem a,h.eventually_mem b] with n k j u v
  have p := h.pos _ (W.sub_mem u v)
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at p ⊢
  linarith only [k,j,p]

theorem Slow.sum (h : Frame B W Z) {I : Type*} (s : Finset I) {f : I → V}
    (hf : ∀ i ∈ s, Slow B W Z c (f i)) : Slow B W Z c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Slow.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add h
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Vectors which are null for all large powers do not matter. -/
theorem Slow.congr (h : Frame B W Z) (s : Slow B W Z c y) (hx : ∃ I : ℕ, (Z^I) x ∈ W)
    (z : ∀ᶠ n in atTop, B ((Z^n) (x-y)) ((Z^n) (x-y)) = 0) : Slow B W Z c x := by
  have a : ∃ I : ℕ, (Z^I) (x-y) ∈ W := by
    have b := h.mem_add hx (y := -y) (by
      obtain ⟨I,hI⟩ := s.1
      exact ⟨I,by rw [map_neg]; exact W.neg_mem hI⟩)
    rwa [← sub_eq_add_neg] at b
  have d : Slow B W Z c (x-y) := ⟨a,0,by
    filter_upwards [z] with n hn
    rw [hn,zero_mul]⟩
  have e := d.add h s
  rwa [sub_add_cancel] at e

theorem Slow.bound (h : Frame B W Z) (s : Slow B W Z c x) (hx : x ∈ W) :
    B (Z x) (Z x) ≤ c^2 * B x x := by
  obtain ⟨_,K,hK⟩ := s
  exact h.rate hx hK

/-- The growth condition in a uniform form. -/
theorem Slow.uniform (h : Frame B W Z) (s : Slow B W Z c x) {I : ℕ} (hI : (Z^I) x ∈ W) (n : ℕ) :
    B ((Z^(n+I)) x) ((Z^(n+I)) x) ≤ c^(2*n) * B ((Z^I) x) ((Z^I) x) := by
  have a (n : ℕ) : Slow B W Z c ((Z^n) x) := by
    obtain ⟨⟨J,hJ⟩,K,hK⟩ := s
    refine ⟨⟨J,?_⟩,K*c^(2*n),?_⟩
    · rw [← Module.End.mul_apply,← pow_add,add_comm,pow_add,Module.End.mul_apply]
      exact h.iterate_keep hJ n
    filter_upwards [(tendsto_add_atTop_nat n).eventually hK] with m hm
    rw [← Module.End.mul_apply,← pow_add]
    refine hm.trans_eq ?_
    rw [mul_add,pow_add]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    have m : (Z^(n+I)) x ∈ W := by
      rw [pow_add,Module.End.mul_apply]
      exact h.iterate_keep hI n
    have b := (a (n+I)).bound h m
    rw [← Module.End.mul_apply,← pow_succ'] at b
    rw [show n+1+I = n+I+1 by ring]
    refine b.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg c)).trans_eq ?_)
    ring

/-- **The growth condition is closed under limits.** -/
theorem Slow.limit (h : Frame B W Z) {J : Type*} {l : Filter J} [l.NeBot] {f : J → V} {I : ℕ}
    (hx : (Z^I) x ∈ W) (hf : ∀ᶠ j in l, (Z^I) (f j) ∈ W ∧ Slow B W Z c (f j))
    (t : ∀ n : ℕ, Tendsto (fun j => B ((Z^n) (f j)) ((Z^n) (f j))) l
      (𝓝 (B ((Z^n) x) ((Z^n) x)))) : Slow B W Z c x := by
  refine ⟨⟨I,hx⟩,B ((Z^I) x) ((Z^I) x) / c^(2*I),?_⟩
  have a (n : ℕ) : B ((Z^(n+I)) x) ((Z^(n+I)) x) ≤ c^(2*n) * B ((Z^I) x) ((Z^I) x) := by
    refine le_of_tendsto_of_tendsto (t _) ((t I).const_mul _) ?_
    filter_upwards [hf] with j hj
    exact hj.2.uniform h hj.1 n
  filter_upwards [eventually_gt_atTop I] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hn
  have b := a (k+1)
  rw [show k+1+I = I+k+1 by ring] at b
  refine b.trans_eq ?_
  rcases eq_or_ne c 0 with z | z
  · subst z
    simp [zero_pow (show 2*(k+1) ≠ 0 by omega),zero_pow (show 2*(I+k+1) ≠ 0 by omega)]
  rw [show 2*(I+k+1) = 2*(k+1) + 2*I by ring,pow_add]
  field_simp

end
end Theory.WilsonFrames
