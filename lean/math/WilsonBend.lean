import math.WilsonMesh

/-!
# Transports in a nearly flat field

`bend x v c c'` is the distance between the two transports from v to v + e_c + e_c'. It is the
distance of a plaquette from 1. If all plaquettes near the site p are flat up to η, then the
transports along two paths from p to a nearby site differ by at most a constant times η. So in the
gauge given by the paths `way x p` all links near p are close to 1 (`comb_flat`).
-/

set_option autoImplicit false

namespace Theory.WilsonBend
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh
open scoped Matrix.Norms.Frobenius
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (x : Cell → Uni N)

/-- The distance of a plaquette from 1. -/
def bend (v : Axis → ℤ) (c c' : Axis) : ℝ :=
  ‖((x (v,c) * x (v + unit c,c') : Uni N) : Matrix N N ℂ) - (x (v,c') * x (v + unit c',c) : Uni N)‖

theorem bend_symm (v : Axis → ℤ) (c c' : Axis) : bend x v c c' = bend x v c' c := norm_sub_rev _ _

theorem bend_self (v : Axis → ℤ) (c : Axis) : bend x v c c = 0 := by simp [bend]

theorem bend_nonneg (v : Axis → ℤ) (c c' : Axis) : 0 ≤ bend x v c c' := norm_nonneg _

theorem bend_le (v : Axis → ℤ) (c c' : Axis) : bend x v c c' ≤ 2 * √(Fintype.card N) :=
  norm_sub_le_two _ _

omit [Extra] in
theorem dist_mul_left (g u v : Uni N) :
    ‖((g * u : Uni N) : Matrix N N ℂ) - (g * v : Uni N)‖ = ‖(u : Matrix N N ℂ) - v‖ := by
  change ‖(g : Matrix N N ℂ) * u - (g : Matrix N N ℂ) * v‖ = _
  rw [← Matrix.mul_sub,norm_uni_mul]

omit [Extra] in
theorem dist_mul_right (g u v : Uni N) :
    ‖((u * g : Uni N) : Matrix N N ℂ) - (v * g : Uni N)‖ = ‖(u : Matrix N N ℂ) - v‖ := by
  change ‖(u : Matrix N N ℂ) * g - (v : Matrix N N ℂ) * g‖ = _
  rw [← Matrix.sub_mul,norm_mul_uni]

omit [Extra] in
theorem dist_tri (u v w : Uni N) :
    ‖(u : Matrix N N ℂ) - w‖ ≤ ‖(u : Matrix N N ℂ) - v‖ + ‖(v : Matrix N N ℂ) - w‖ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem bend_regauge (h : (Axis → ℤ) → Uni N) (v : Axis → ℤ) (c c' : Axis) :
    bend (regauge h x) v c c' = bend x v c c' := by
  have e (c c' : Axis) : regauge h x (v,c) * regauge h x (v + unit c,c') =
      h v * (x (v,c) * x (v + unit c,c')) * (h (v + unit c + unit c'))⁻¹ := by
    rw [regauge_apply,regauge_apply]
    group
  rw [bend,e,e,add_right_comm v (unit c') (unit c),dist_mul_right,dist_mul_left,bend]

theorem bend_shift (w v : Axis → ℤ) (c c' : Axis) :
    bend (shift w x) v c c' = bend x (v + w) c c' := by
  simp only [bend,shift,add_right_comm]

/-- A ladder of n plaquettes. -/
theorem ladder_ahead {η : ℝ} (v : Axis → ℤ) (c c' : Axis) (n : ℕ)
    (h : ∀ t : ℤ, 0 ≤ t → t < n → bend x (v + t • unit c') c' c ≤ η) :
    ‖((leg x v c' n * x (v + (n:ℤ) • unit c',c) : Uni N) : Matrix N N ℂ) -
      (x (v,c) * leg x (v + unit c) c' n : Uni N)‖ ≤ n * η := by
  induction n with
  | zero => simp [leg_zero]
  | succ n ih =>
    have a := ih fun t t0 t1 => h t t0 (by push_cast; omega)
    have b := h n (by omega) (by push_cast; omega)
    have e1 : v + ((n+1 : ℕ) : ℤ) • unit c' = v + (n:ℤ) • unit c' + unit c' := by
      push_cast
      rw [add_smul,one_smul,add_assoc]
    have e2 : v + unit c + (n:ℤ) • unit c' = v + (n:ℤ) • unit c' + unit c := add_right_comm _ _ _
    have s1 : leg x v c' ((n+1 : ℕ) : ℤ) = leg x v c' n * x (v + (n:ℤ) • unit c',c') := by
      push_cast
      exact leg_succ _ _ _ _
    have s2 : leg x (v + unit c) c' ((n+1 : ℕ) : ℤ) =
        leg x (v + unit c) c' n * x (v + (n:ℤ) • unit c' + unit c,c') := by
      push_cast
      rw [leg_succ,e2]
    rw [s1,s2,e1]
    refine (dist_tri _ (leg x v c' n * (x (v + (n:ℤ) • unit c',c) *
      x (v + (n:ℤ) • unit c' + unit c,c'))) _).trans ?_
    rw [mul_assoc (leg x v c' n),dist_mul_left,← mul_assoc (leg x v c' n) (x _) (x _),
      ← mul_assoc (x (v,c)),dist_mul_right]
    push_cast
    rw [add_mul,one_mul,add_comm]
    exact add_le_add a b

theorem ladder {η : ℝ} (v : Axis → ℤ) (c c' : Axis) (n : ℤ)
    (h : ∀ t : ℤ, min 0 n ≤ t → t < max 0 n → bend x (v + t • unit c') c' c ≤ η) :
    ‖((leg x v c' n * x (v + n • unit c',c) : Uni N) : Matrix N N ℂ) -
      (x (v,c) * leg x (v + unit c) c' n : Uni N)‖ ≤ |(n:ℝ)| * η := by
  rcases Int.eq_nat_or_neg n with ⟨k,rfl | rfl⟩
  · refine (ladder_ahead x v c c' k fun t t0 t1 => h t ?_ ?_).trans_eq ?_
    · rwa [min_eq_left (Nat.cast_nonneg k)]
    · rwa [max_eq_right (Nat.cast_nonneg k)]
    · simp
  · let w := v - (k:ℤ) • unit c'
    have a := ladder_ahead (η := η) x w c c' k fun t t0 t1 => by
      have e : w + t • unit c' = v + (t - k) • unit c' := by
        simp only [w]
        module
      rw [e]
      refine h _ ?_ ?_
      · rw [min_eq_right (by omega)]
        omega
      · rw [max_eq_left (by omega)]
        omega
    have e1 : w + (k:ℤ) • unit c' = v := sub_add_cancel _ _
    have e2 : v + unit c - (k:ℤ) • unit c' = w + unit c := by
      simp only [w]
      abel
    have e3 : v + (-(k:ℤ)) • unit c' = w := by
      simp only [w]
      module
    rw [e1] at a
    rw [leg_neg,leg_neg,e2,e3]
    change ‖(((leg x w c' k)⁻¹ * x (w,c) : Uni N) : Matrix N N ℂ) -
      (x (v,c) * (leg x (w + unit c) c' k)⁻¹ : Uni N)‖ ≤ _
    rw [← dist_mul_left (leg x w c' k),← dist_mul_right (leg x (w + unit c) c' k),norm_sub_rev]
    simp only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel,mul_one]
    rw [show |((-(k:ℤ) : ℤ) : ℝ)| = k by simp]
    exact a

variable (A : Finset Axis) (r : ℕ)

/-- All plaquettes of the brick are flat up to η. -/
def Flat (η : ℝ) : Prop := ∀ w ∈ brick A r, ∀ c ∈ A, ∀ c' ∈ A, bend x w c c' ≤ η

variable {A r} {x}

theorem brick_mid {v : Axis → ℤ} (hv : v ∈ brick A r) {c : Axis} (hc : c ∈ A) {n t : ℤ}
    (h : |v c + n| ≤ r) (t0 : min 0 n ≤ t) (t1 : t ≤ max 0 n) : v + t • unit c ∈ brick A r := by
  rw [mem_brick] at hv ⊢
  intro i
  have a := hv i
  have e : (v + t • unit c) i = if i = c then v i + t else v i := by
    by_cases j : i = c
    · subst j; simp [unit]
    · simp [unit,j]
  rw [e]
  by_cases j : i = c
  · subst j
    rw [ite_eq_left hc] at a ⊢
    rw [ite_eq_left rfl]
    have b := abs_le.mp h
    rcases le_total 0 n with z | z
    · rw [min_eq_left z] at t0
      rw [max_eq_right z] at t1
      omega
    · rw [min_eq_right z] at t0
      rw [max_eq_left z] at t1
      omega
  · rwa [ite_eq_right j]

theorem brick_abs {v : Axis → ℤ} (hv : v ∈ brick A r) (c : Axis) : |v c| ≤ r := by
  have a := mem_brick.mp hv c
  split_ifs at a with h
  · exact abs_le.mpr a
  · rw [a,abs_zero]
    exact Nat.cast_nonneg r

/-- The path b along the axes of the list l stays in the brick, if it starts at v. -/
def Stays (A : Finset Axis) (r : ℕ) (v b : Axis → ℤ) (l : List Axis) : Prop :=
  ∀ i ∈ l, |v i + b i| ≤ r ∧ (i ∉ A → b i = 0)

theorem Stays.move {v b : Axis → ℤ} {c : Axis} {l : List Axis} (h : Stays A r v b (c :: l))
    (hc : c ∉ l) : Stays A r (v + b c • unit c) b l := fun i hi => by
  have j : ¬i = c := fun j => hc (j ▸ hi)
  have e : (v + b c • unit c) i = v i := by simp [unit,j]
  rw [e]
  exact h i (List.mem_cons_of_mem c hi)

theorem Stays.mem {v b : Axis → ℤ} {c : Axis} {l : List Axis} (h : Stays A r v b (c :: l))
    (hv : v ∈ brick A r) : v + b c • unit c ∈ brick A r := by
  obtain ⟨a,z⟩ := h c (by simp)
  by_cases hc : c ∈ A
  · exact brick_mid hv hc a (min_le_right _ _) (le_max_right _ _)
  · rwa [z hc,zero_smul,add_zero]

theorem slide_leg {η : ℝ} (η0 : 0 ≤ η) (flat : Flat x A r η) {v b : Axis → ℤ} {c c' : Axis}
    {l : List Axis} (h : Stays A r v b (c' :: l)) (hv : v ∈ brick A r) (hc : c ∈ A) :
    ‖((leg x v c' (b c') * x (v + b c' • unit c',c) : Uni N) : Matrix N N ℂ) -
      (x (v,c) * leg x (v + unit c) c' (b c') : Uni N)‖ ≤ 2 * r * η := by
  obtain ⟨a,z⟩ := h c' (by simp)
  by_cases hc' : c' ∈ A
  · refine (ladder (η := η) x v c c' (b c') fun t t0 t1 => ?_).trans ?_
    · exact flat _ (brick_mid hv hc' a t0 t1.le) _ hc' _ hc
    · refine mul_le_mul_of_nonneg_right ?_ η0
      have a1 := abs_le.mp a
      have a2 := abs_le.mp (brick_abs hv c')
      rw [abs_le]
      constructor
      · have : -(2*(r:ℤ)) ≤ b c' := by omega
        exact_mod_cast this
      · have : b c' ≤ 2*(r:ℤ) := by omega
        exact_mod_cast this
  · rw [z hc',leg_zero,leg_zero,zero_smul,add_zero,one_mul,mul_one,sub_self,norm_zero]
    positivity

/-- A link is moved along a path. -/
theorem slide {η : ℝ} (η0 : 0 ≤ η) (flat : Flat x A r η) {b : Axis → ℤ} {c : Axis} (hc : c ∈ A)
    (l : List Axis) (nd : l.Nodup) {v : Axis → ℤ} (h : Stays A r v b l)
    (hv : v ∈ brick A r) :
    ‖((trek x b l v * x (v + total b l,c) : Uni N) : Matrix N N ℂ) -
      (x (v,c) * trek x b l (v + unit c) : Uni N)‖ ≤ l.length * (2 * r * η) := by
  induction l generalizing v with
  | nil => simp [trek,total]
  | cons c' l ih =>
    obtain ⟨n1,n2⟩ := List.nodup_cons.mp nd
    have i := ih n2 (h.move n1) (h.mem hv)
    have s := slide_leg η0 flat h hv hc
    have e : v + total b (c' :: l) = v + b c' • unit c' + total b l := by
      simp only [total,List.map_cons,List.sum_cons,add_assoc]
    have e' : v + unit c + b c' • unit c' = v + b c' • unit c' + unit c := add_right_comm _ _ _
    rw [trek,trek,e,e']
    refine (dist_tri _ (leg x v c' (b c') * (x (v + b c' • unit c',c) *
      trek x b l (v + b c' • unit c' + unit c))) _).trans ?_
    rw [mul_assoc (leg x v c' (b c')),dist_mul_left,← mul_assoc (leg x v c' (b c')) (x _),
      ← mul_assoc (x (v,c)),dist_mul_right]
    rw [List.length_cons]
    push_cast
    rw [add_mul,one_mul]
    exact add_le_add i s

/-- A path and the path which is longer by one link. -/
theorem lengthen {η : ℝ} (η0 : 0 ≤ η) (flat : Flat x A r η) {b : Axis → ℤ} {c : Axis} (hc : c ∈ A)
    (l : List Axis) (nd : l.Nodup) (hl : c ∈ l) {v : Axis → ℤ} (h : Stays A r v b l)
    (hv : v ∈ brick A r) :
    ‖((trek x b l v * x (v + total b l,c) : Uni N) : Matrix N N ℂ) -
      (trek x (b + unit c) l v : Uni N)‖ ≤ l.length * (2 * r * η) := by
  induction l generalizing v with
  | nil => simp at hl
  | cons c' l ih =>
    obtain ⟨n1,n2⟩ := List.nodup_cons.mp nd
    have e : v + total b (c' :: l) = v + b c' • unit c' + total b l := by
      simp only [total,List.map_cons,List.sum_cons,add_assoc]
    have ρ0 : 0 ≤ 2 * r * η := by positivity
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,trek,trek,e]
    by_cases j : c' = c
    · subst j
      have i := slide η0 flat hc l n2 (h.move n1) (h.mem hv)
      have u : (b + unit c') c' = b c' + 1 := by simp [unit]
      have same : trek x (b + unit c') l (v + (b c' + 1) • unit c') =
          trek x b l (v + b c' • unit c' + unit c') := by
        rw [add_smul,one_smul,← add_assoc]
        generalize v + b c' • unit c' + unit c' = w
        clear i h hv ih nd e hl n2
        induction l generalizing w with
        | nil => rfl
        | cons a l ih =>
          have ha : a ≠ c' := fun k => n1 (by simp [k])
          have q : (b + unit c') a = b a := by simp [unit,ha]
          rw [trek,trek,q,ih fun k => n1 (List.mem_cons_of_mem _ k)]
      rw [u,same,leg_succ,mul_assoc (leg x v c' (b c')) (trek x b l _),
        mul_assoc (leg x v c' (b c')) (x _),dist_mul_left]
      exact i.trans (le_add_of_nonneg_right ρ0)
    · have q : (b + unit c) c' = b c' := by simp [unit,j]
      have i := ih n2 ((List.mem_cons.mp hl).resolve_left fun k => j k.symm) (h.move n1) (h.mem hv)
      rw [q,mul_assoc (leg x v c' (b c')) (trek x b l _),dist_mul_left]
      exact i.trans (le_add_of_nonneg_right ρ0)

/-- **The gauge of the paths from the origin.** Near a point where the field is flat all links are
close to 1 in this gauge. -/
theorem comb_flat {η : ℝ} (η0 : 0 ≤ η) (flat : Flat x A r η) {b : Axis → ℤ} (hb : b ∈ brick A r)
    {c : Axis} (hc : c ∈ A) :
    ‖((regauge (way x 0) x (b,c) : Uni N) : Matrix N N ℂ) - 1‖ ≤
      Fintype.card Axis * (2 * r * η) := by
  have z : (0 : Axis → ℤ) ∈ brick A r := zero_brick
  have a := lengthen η0 flat hc (List.finRange _) (List.nodup_finRange _) (List.mem_finRange c)
    (v := 0) (b := b) (fun i _ => ⟨by rw [Pi.zero_apply,zero_add]; exact brick_abs hb i,fun k => by
      have := mem_brick.mp hb i
      rwa [ite_eq_right k] at this⟩) z
  rw [total_all,zero_add,List.length_finRange] at a
  have e : ‖((regauge (way x 0) x (b,c) : Uni N) : Matrix N N ℂ) - (1 : Uni N)‖ =
      ‖((way x 0 b * x (b,c) : Uni N) : Matrix N N ℂ) - (way x 0 (b + unit c) : Uni N)‖ := by
    rw [regauge_apply,← dist_mul_right (way x 0 (b + unit c)),inv_mul_cancel_right,one_mul]
  rw [Fintype.card_fin]
  exact e.trans_le a

theorem lane_brick {c : Axis} (hc : c ∈ A) {n : ℤ} (h : |n| ≤ r) : n • unit c ∈ brick A r := by
  rw [mem_brick]
  intro i
  have b := abs_le.mp h
  by_cases j : i = c
  · subst j
    rw [ite_eq_left hc]
    simpa [unit] using b
  · have z : (n • unit c : Axis → ℤ) i = 0 := by simp [unit,j]
    rw [z]
    split_ifs
    · have : (0:ℤ) ≤ r := Nat.cast_nonneg r
      omega
    · rfl

/-- A straight line is moved along a path. -/
theorem slide_leg_far {η : ℝ} (η0 : 0 ≤ η) (flat : Flat x A r η) {m : ℕ} {b : Axis → ℤ}
    (hb : b ∈ brick A m) {c : Axis} (hc : c ∈ A) (n : ℕ) (hr : n + m ≤ r) :
    ‖((way x 0 b * leg x b c n : Uni N) : Matrix N N ℂ) -
      (leg x 0 c n * way x ((n:ℤ) • unit c) b : Uni N)‖ ≤ n * (Fintype.card Axis * (2 * r * η)) := by
  induction n with
  | zero => simp [leg_zero]
  | succ n ih =>
    have i := ih (by omega)
    have st : Stays A r ((n:ℤ) • unit c) b (List.finRange _) := fun i _ => by
      have e := brick_abs hb i
      have e0 := mem_brick.mp hb i
      refine ⟨?_,fun k => by rwa [ite_eq_right k] at e0⟩
      have z : |((n:ℤ) • unit c : Axis → ℤ) i| ≤ n := by
        by_cases j : i = c
        · subst j; simp [unit]
        · simp [unit,j]
      calc _ ≤ |((n:ℤ) • unit c : Axis → ℤ) i| + |b i| := abs_add_le _ _
        _ ≤ n + m := add_le_add z e
        _ ≤ r := by exact_mod_cast (by omega : n + m ≤ r)
    have k := slide η0 flat hc (List.finRange _) (List.nodup_finRange _) st
      (lane_brick hc (by rw [Nat.abs_cast]; exact_mod_cast (by omega : n ≤ r)))
    rw [total_all,List.length_finRange] at k
    have e1 : ((n+1 : ℕ) : ℤ) • (unit c : Axis → ℤ) = (n:ℤ) • unit c + unit c := by
      rw [Nat.cast_succ,add_smul,one_smul]
    have s1 : leg x b c ((n+1 : ℕ) : ℤ) = leg x b c n * x ((n:ℤ) • unit c + b,c) := by
      rw [Nat.cast_succ,leg_succ,add_comm b]
    have s2 : leg x 0 c ((n+1 : ℕ) : ℤ) = leg x 0 c n * x ((n:ℤ) • unit c,c) := by
      rw [Nat.cast_succ,leg_succ,zero_add]
    rw [s1,s2,e1]
    refine (dist_tri _ (leg x 0 c n * (way x ((n:ℤ) • unit c) b * x ((n:ℤ) • unit c + b,c))) _).trans ?_
    rw [← mul_assoc (way x 0 b),← mul_assoc (leg x 0 c n) (way x _ b),dist_mul_right,
      mul_assoc (leg x 0 c n) (way x _ b),mul_assoc (leg x 0 c n) (x _),dist_mul_left,Nat.cast_succ,
      add_mul,one_mul]
    refine add_le_add i ?_
    rw [Fintype.card_fin]
    exact k

/-- **All members of a block average are close to the straight line** if the field is flat. -/
theorem strand_flat {η : ℝ} (η0 : 0 ≤ η) {m : ℕ} (flat : Flat x A (3*m+1) η) {b : Axis → ℤ}
    (hb : b ∈ brick A m) {c : Axis} (hc : c ∈ A) :
    ‖((strand m x (0,c) b : Uni N) : Matrix N N ℂ) - leg x 0 c (wide m)‖ ≤
      (2*m+1) * (Fintype.card Axis * (2 * (3*m+1) * η)) := by
  have k := slide_leg_far η0 flat hb hc (2*m+1) (by omega)
  have e : ((2*m+1 : ℕ) : ℤ) = wide m := by simp [wide]
  rw [e] at k
  have s : strand m x (0,c) b = way x 0 b * leg x b c (wide m) * (way x (wide m • unit c) b)⁻¹ := by
    simp only [strand,smul_zero,zero_add]
  rw [s,← dist_mul_right (way x (wide m • unit c) b),inv_mul_cancel_right]
  push_cast at k ⊢
  exact k

/-- The block average is close to the straight line if the field is flat. -/
theorem knit_flat {η : ℝ} (η0 : 0 ≤ η) {m : ℕ} (flat : Flat x A (3*m+1) η) {c : Axis} (hc : c ∈ A) :
    ‖((knit A m x (0,c) : Uni N) : Matrix N N ℂ) - leg x 0 c (wide m)‖ ≤
      (2*m+1) * (Fintype.card Axis * (2 * (3*m+1) * η)) := by
  have o : strand m x (0,c) 0 = leg x 0 c (wide m) := by
    simp only [strand,way_zero,inv_one,mul_one,one_mul,smul_zero,add_zero]
  have k := norm_mid_sub (s := brick A m) (o := 0) (u := strand m x (0,c))
  rw [o] at k
  exact k.trans (Finset.expect_le ⟨0,zero_brick⟩ fun b hb => strand_flat η0 flat hb hc)

end
end Theory.WilsonBend
