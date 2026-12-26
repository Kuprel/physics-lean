import math.WilsonCharge
import math.WilsonSector

/-!
# The axial gauge

`line x v` is the product of the time links from time 0 to the site v, and `axial x` is the
configuration x in the gauge given by `line x`. All its time links are 1, and at time 0 it agrees
with x on the spatial links. The map `axial` commutes with the translations and the reflection
which fix the time axis, and a change of gauge of x acts on `axial x` through its values at time 0
(`axial_regauge`).

`above x` holds the slices 1, 2, … of `axial x`, and `below x` holds the slices 0, -1, … in the
reflected order.
-/

set_option autoImplicit false

namespace Theory.WilsonAxial
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonStrongCoupling Theory.WilsonCharge
noncomputable section

section
variable [Extra]

/-- The site at time 0 with the same position. -/
def base (v : Axis → ℤ) : Axis → ℤ := Function.update v 0 0

theorem base_zero (v : Axis → ℤ) : base v 0 = 0 := by simp [base]

theorem base_ne (v : Axis → ℤ) {a : Axis} (h : a ≠ 0) : base v a = v a := by simp [base,h]

theorem base_self {v : Axis → ℤ} (h : v 0 = 0) : base v = v := by
  rw [base,← h,Function.update_eq_self]

theorem base_step (v : Axis → ℤ) (a : Axis → ℤ) (h : ∀ i, i ≠ 0 → a i = 0) :
    base (v + a) = base v := by
  funext i
  by_cases k : i = 0
  · subst k; rw [base_zero,base_zero]
  rw [base_ne _ k,base_ne _ k,Pi.add_apply,h i k,add_zero]

theorem base_up (v : Axis → ℤ) : base (v + unit 0) = base v :=
  base_step v _ fun i h => by simp [unit,h]

theorem base_add (v a : Axis → ℤ) (h : a 0 = 0) : base (v + a) = base v + a := by
  funext i
  by_cases k : i = 0
  · subst k; rw [base_zero,Pi.add_apply,base_zero,h,add_zero]
  rw [base_ne _ k,Pi.add_apply,Pi.add_apply,base_ne _ k]

theorem base_flip (v : Axis → ℤ) (t : ℤ) : base (Function.update v 0 t) = base v := by
  simp [base]

/-- Functions on the sites which agree at time 0 and satisfy the same recursion in time agree. -/
theorem site_ext {A : Type} (f g : (Axis → ℤ) → A) (S : (Axis → ℤ) → A ≃ A)
    (z : ∀ v, v 0 = 0 → f v = g v) (hf : ∀ v, f (v + unit 0) = S v (f v))
    (hg : ∀ v, g (v + unit 0) = S v (g v)) : f = g := by
  funext v
  have u (t : ℤ) : f (Function.update v 0 t) = g (Function.update v 0 t) := by
    have e (t : ℤ) : Function.update v 0 (t+1) = Function.update v 0 t + unit 0 := by
      funext i
      by_cases k : i = 0
      · subst k; simp [unit]
      simp [unit,k]
    induction t using Int.induction_on with
    | zero => exact z _ (by simp)
    | succ n ih => rw [e,hf,hg,ih]
    | pred n ih =>
      have a := e (-(n:ℤ)-1)
      rw [sub_add_cancel] at a
      rw [a,hf,hg] at ih
      exact (S _).injective ih
  simpa using u (v 0)

end

section
variable [Extra]
variable {G : Type} [Group G]

/-- The product of the time links from time 0 to v. -/
def line (x : Cell → G) (v : Axis → ℤ) : G :=
  if 0 ≤ v 0 then path 0 (base v) (v 0).toNat x else (path 0 v (-(v 0)).toNat x)⁻¹

theorem line_zero (x : Cell → G) {v : Axis → ℤ} (h : v 0 = 0) : line x v = 1 := by
  simp [line,h,path]

theorem line_step (x : Cell → G) (v : Axis → ℤ) :
    line x (v + unit 0) = line x v * x (v,0) := by
  have c : (v + unit 0) 0 = v 0 + 1 := by simp [unit]
  rcases le_or_gt 0 (v 0) with h | h
  · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h
    have e : base v + n • unit 0 = v := by
      funext i
      by_cases k : i = 0
      · subst k; rw [Pi.add_apply,base_zero,tick_self,zero_add,hn]
      rw [Pi.add_apply,base_ne _ k,tick_ne n k,add_zero]
    rw [line,line,ite_eq_left (by omega),ite_eq_left h,base_up,c,hn,Int.toNat_natCast,
      show ((n:ℤ)+1).toNat = n+1 by omega,path,e]
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(v 0) - 1 by omega)
  have t : (-(v 0)).toNat = 1+n := by omega
  have p := path_add (0:Axis) v 1 n x
  rw [path_one,one_smul] at p
  by_cases k : v 0 = -1
  · have n0 : n = 0 := by omega
    subst n0
    rw [line_zero x (by omega),line,ite_eq_right (by omega),t,p]
    simp [path]
  rw [line,line,ite_eq_right (by omega),ite_eq_right (by omega),c,t,show (-(v 0 + 1)).toNat = n by omega,p]
  group

theorem line_unique (x : Cell → G) (g : (Axis → ℤ) → G) (z : ∀ v, v 0 = 0 → g v = 1)
    (s : ∀ v, g (v + unit 0) = g v * x (v,0)) : g = line x :=
  site_ext g (line x) (fun v => Equiv.mulRight (x (v,0)))
    (fun v h => (z v h).trans (line_zero x h).symm) s (line_step x)

/-- The configuration in the axial gauge. -/
def axial (x : Cell → G) : Cell → G := regauge (line x) x

theorem axial_time (x : Cell → G) (v : Axis → ℤ) : axial x (v,0) = 1 := by
  rw [axial,regauge_apply]
  change line x v * x (v,0) * (line x (v + unit 0))⁻¹ = 1
  rw [line_step]
  group

theorem time_unit {i : Axis} (h : i ≠ 0) (v : Axis → ℤ) : (v + unit i) 0 = v 0 := by
  simp [unit,h.symm]

/-- At time 0 nothing changes. -/
theorem axial_here (x : Cell → G) {e : Cell} (h : e.1 0 = 0) (k : e.2 ≠ 0) : axial x e = x e := by
  rw [axial,regauge_apply,line_zero x h,line_zero x ((time_unit k e.1).trans h)]
  group

theorem line_regauge (g : (Axis → ℤ) → G) (x : Cell → G) :
    line (regauge g x) = fun v => g (base v) * line x v * (g v)⁻¹ := by
  refine (line_unique _ _ (fun v h => ?_) fun v => ?_).symm
  · rw [base_self h,line_zero x h]
    group
  rw [base_up,line_step,regauge_apply]
  change _ = _ * (g v * x (v,0) * (g (v + unit 0))⁻¹)
  group

/-- A change of gauge acts through its values at time 0. -/
theorem axial_regauge (g : (Axis → ℤ) → G) (x : Cell → G) :
    axial (regauge g x) = regauge (fun v => g (base v)) (axial x) := by
  rw [axial,line_regauge,axial,regauge_regauge,regauge_regauge]
  congr 1
  funext v
  group

theorem line_shift (a : Axis → ℤ) (h : a 0 = 0) (x : Cell → G) :
    line (shift a x) = fun v => line x (v + a) := by
  refine (line_unique _ _ (fun v k => line_zero x (by rw [Pi.add_apply,k,h,add_zero]))
    fun v => ?_).symm
  rw [add_right_comm,line_step]
  rfl

theorem axial_shift (a : Axis → ℤ) (h : a 0 = 0) (x : Cell → G) :
    axial (shift a x) = shift a (axial x) := by
  rw [axial,axial,shift_regauge,line_shift a h]

/-- One step in time changes the gauge by the time links at time 0. -/
theorem axial_up (x : Cell → G) : shift (unit 0) (axial x) =
    regauge (fun v => x (base v,0)) (axial (shift (unit 0) x)) := by
  have a : (fun v => line x (v + unit 0)) =
      fun v => x (base v,0) * line (shift (unit 0) x) v := by
    refine site_ext _ _ (fun v => Equiv.mulRight (x (v + unit 0,0))) (fun v h => ?_)
      (fun v => line_step x _) fun v => ?_
    · rw [line_step,line_zero x h,line_zero _ h,base_self h]
      group
    · rw [base_up,line_step]
      exact (mul_assoc _ _ _).symm
  rw [axial,axial,shift_regauge,regauge_regauge,a]

theorem flip_time (v : Axis → ℤ) :
    (WilsonVacuum.flip (v,0)).1 + unit 0 = Function.update v 0 (-(v 0)) := by
  funext i
  by_cases k : i = 0
  · subst k; simp [WilsonVacuum.flip,unit]
  simp [WilsonVacuum.flip,unit,k]

theorem line_reflect (x : Cell → G) :
    line (reflect x) = fun v => line x (Function.update v 0 (-(v 0))) := by
  refine (line_unique _ _ (fun v h => line_zero x (by simp [h])) fun v => ?_).symm
  have e : Function.update (v + unit 0) 0 (-((v + unit 0) 0)) = (WilsonVacuum.flip (v,0)).1 := by
    funext i
    by_cases k : i = 0
    · subst k; simp [WilsonVacuum.flip,unit]; ring
    simp [WilsonVacuum.flip,unit,k]
  have s := line_step x (WilsonVacuum.flip (v,0)).1
  rw [flip_time] at s
  rw [e,s]
  change _ = _ * (x (WilsonVacuum.flip (v,0)))⁻¹
  change _ = _ * x (WilsonVacuum.flip (v,0)) * _
  group

theorem update_unit {i : Axis} (h : i ≠ 0) (v : Axis → ℤ) (t : ℤ) :
    Function.update (v + unit i) 0 t = Function.update v 0 t + unit i := by
  funext k
  by_cases q : k = 0
  · subst q; simp [unit,h.symm]
  simp [q]

theorem axial_reflect (x : Cell → G) : axial (reflect x) = reflect (axial x) := by
  funext ⟨v,i⟩
  by_cases h : i = 0
  · subst h
    rw [axial_time]
    change 1 = (axial x (WilsonVacuum.flip (v,0)))⁻¹
    rw [show WilsonVacuum.flip (v,(0:Axis)) = ((WilsonVacuum.flip (v,(0:Axis))).1,0) from rfl,
      axial_time,inv_one]
  have f : reflect x (v,i) = x (Function.update v 0 (-(v 0)),i) := by
    simp only [reflect,WilsonVacuum.flip,ite_eq_right h]
  have g : reflect (axial x) (v,i) = axial x (Function.update v 0 (-(v 0)),i) := by
    simp only [reflect,WilsonVacuum.flip,ite_eq_right h]
  rw [g,axial,axial,regauge_apply,regauge_apply,f,line_reflect]
  change _ * _ * (line x (Function.update (v + unit i) 0 (-((v + unit i) 0))))⁻¹ = _
  rw [time_unit h,update_unit h]

/-! ## The reflection of another axis -/

theorem line_along {a : Axis} (h : a ≠ 0) (x : Cell → G) :
    line (reflectAlong a x) = fun v => line x (Function.update v a (-(v a))) := by
  refine (line_unique _ _ (fun v k => line_zero x (by simp [h.symm,k])) fun v => ?_).symm
  have e : Function.update (v + unit 0) a (-((v + unit 0) a)) =
      Function.update v a (-(v a)) + unit 0 := by
    funext i
    by_cases k : i = a
    · subst k; simp [unit,h]
    simp [k]
  rw [e,line_step]
  simp only [reflectAlong,ite_eq_right h.symm]

theorem axial_along {a : Axis} (h : a ≠ 0) (x : Cell → G) :
    axial (reflectAlong a x) = reflectAlong a (axial x) := by
  funext ⟨v,i⟩
  by_cases k : i = a
  · subst k
    have e : Function.update (v + unit i) i (-((v + unit i) i)) =
        Function.update v i (-(v i) - 1) := by
      funext j
      by_cases q : j = i
      · subst q; simp [unit]; ring
      simp [unit,q]
    have e' : Function.update v i (-(v i) - 1) + unit i = Function.update v i (-(v i)) := by
      funext j
      by_cases q : j = i
      · subst q; simp [unit]
      simp [unit,q]
    simp only [axial,regauge_apply,reflectAlong,ite_true,line_along h,e,e']
    group
  have e : Function.update (v + unit i) a (-((v + unit i) a)) =
      Function.update v a (-(v a)) + unit i := by
    funext j
    by_cases q : j = a
    · subst q; simp [unit,Ne.symm k]
    simp [q]
  simp only [axial,regauge_apply,reflectAlong,ite_eq_right k,line_along h,e]

/-! ## The links which are read -/

theorem line_local {x y : Cell → G} {v : Axis → ℤ} (h : ∀ t : ℤ,
    (0 ≤ t ∧ t < v 0) ∨ (v 0 ≤ t ∧ t < 0) →
      x (Function.update v 0 t,0) = y (Function.update v 0 t,0)) : line x v = line y v := by
  have e (w : Axis → ℤ) (b : ∀ i, i ≠ 0 → w i = v i) (k : ℕ) :
      w + k • unit 0 = Function.update v 0 (w 0 + k) := by
    funext i
    by_cases q : i = 0
    · subst q; simp [unit]
    simp [unit,q,b i q]
  unfold line
  split_ifs with q
  · refine path_local fun k hk => ?_
    rw [e _ (fun i hi => base_ne v hi) k,base_zero]
    exact h _ (Or.inl (by omega))
  refine congrArg _ (path_local fun k hk => ?_)
  rw [e _ (fun _ _ => rfl) k]
  exact h _ (Or.inr (by omega))

/-- At a nonnegative time the axial configuration reads the links between time 0 and this time. -/
theorem axial_local {x y : Cell → G} {e : Cell} (h0 : 0 ≤ e.1 0) (k : e.2 ≠ 0) (s : x e = y e)
    (h : ∀ t : ℤ, 0 ≤ t → t < e.1 0 → x (Function.update e.1 0 t,0) = y (Function.update e.1 0 t,0) ∧
      x (Function.update e.1 0 t + unit e.2,0) = y (Function.update e.1 0 t + unit e.2,0)) :
    axial x e = axial y e := by
  have a : line x e.1 = line y e.1 := line_local fun t ht => (h t (by omega) (by omega)).1
  have b : line x (e.1 + unit e.2) = line y (e.1 + unit e.2) := line_local fun t ht => by
    rw [time_unit k] at ht
    rw [update_unit k]
    exact (h t (by omega) (by omega)).2
  rw [axial,axial,regauge_apply,regauge_apply,a,b,s]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem line_cont (v : Axis → ℤ) : Continuous fun x : Cell → G => line x v := by
  unfold line
  split_ifs
  · exact path_cont _ _ _
  exact (path_cont _ _ _).inv

theorem axial_cont : Continuous (axial (G := G)) := by
  refine continuous_pi fun e => ?_
  simp only [axial,regauge_apply]
  exact ((line_cont _).mul (continuous_apply _)).mul (line_cont _).inv

end

end
end Theory.WilsonAxial
