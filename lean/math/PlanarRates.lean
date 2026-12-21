import math.UnsolvedTargets

/-!
# Reading the all-orders expansion in U28

The definition in the open target fixes successive coefficients uniquely.
Removing the leading constant and multiplying by rank squared shifts the
expansion by one order. All statements allow finitely many exceptional ranks.
-/
namespace Theory.PlanarRates
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter Topology

abbrev Series := ℕ → ℝ

def next (f : Series) (a : ℝ) : Series := fun N => (N:ℝ)^2 * (f N - a)

def shift (k : ℕ) (c : Series) : Series := fun j => c (k+j)

def scale (k : ℕ) (f : Series) : Series := fun N => (N:ℝ)^(2*k)*f N

variable {f g c d : Series}

theorem congr (e : f =ᶠ[atTop] g) (a : evenExpansion f c) : evenExpansion g c := by
  intro h
  refine (a h).congr' ?_
  filter_upwards [e] with N p
  simp only [p]

theorem leading (a : evenExpansion f c) : Tendsto f atTop (𝓝 (c 0)) := by
  simpa using (a 0).add_const (c 0)

theorem remove {N : ℕ} (n : 0 < N) (f c : Series) (h : ℕ) :
    (N:ℝ)^(2*(h+1))*(f N - ∑ j ∈ Finset.range (h+2), c j / (N:ℝ)^(2*j)) =
      (N:ℝ)^(2*h)*(next f (c 0) N -
        ∑ j ∈ Finset.range (h+1), shift 1 c j / (N:ℝ)^(2*j)) := by
  have v : (N:ℝ)^2 * (∑ j ∈ Finset.range (h+1), c (j+1)/(N:ℝ)^(2*(j+1))) =
      ∑ j ∈ Finset.range (h+1), shift 1 c j / (N:ℝ)^(2*j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.mul_add,mul_one,pow_add,shift,Nat.add_comm 1]
    have e : 0 < (N:ℝ) := by positivity
    field_simp
  rw [Finset.sum_range_succ',← v,next,Nat.mul_add,mul_one,pow_add,Nat.mul_zero,pow_zero,div_one]
  ring

theorem recurse : evenExpansion f c ↔
    Tendsto f atTop (𝓝 (c 0)) ∧ evenExpansion (next f (c 0)) (shift 1 c) := by
  constructor
  · intro h
    refine ⟨leading h,fun i => (h (i+1)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N n using remove n f c i
  rintro ⟨e,h⟩ (_|i)
  · simpa using e.sub_const (c 0)
  refine (h i).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N n using (remove n f c i).symm

theorem unique (a : evenExpansion f c) (b : evenExpansion f d) : c = d := by
  funext j
  induction j generalizing f c d with
  | zero => exact tendsto_nhds_unique (leading a) (leading b)
  | succ j ih =>
    have e := tendsto_nhds_unique (leading a) (leading b)
    have z := (recurse.mp b).2
    rw [← e] at z
    simpa only [shift,Nat.add_comm 1] using ih (recurse.mp a).2 z

theorem const (a : ℝ) :
    evenExpansion (fun _ => a) (fun j => if j = 0 then a else 0) := by
  intro h
  have v (N : ℕ) :
      (∑ j ∈ Finset.range (h+1), (if j = 0 then a else 0) / (N:ℝ)^(2*j)) = a := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    exact fun j _ n => by simp [n]
  simp [v]

theorem lower (a : evenExpansion f c) :
    evenExpansion (fun N => f N / (N:ℝ)^2) (fun j => if j = 0 then 0 else c (j-1)) := by
  rw [recurse]
  constructor
  · simpa using (leading a).div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have e : shift 1 (fun j => if j = 0 then (0:ℝ) else c (j-1)) = c := by
    funext j
    simp [shift,Nat.add_comm 1]
  rw [e]
  apply congr _ a
  filter_upwards [eventually_gt_atTop 0] with N n
  have v : 0 < (N:ℝ) := by positivity
  simp [next,mul_div_cancel₀ _ (show (N:ℝ)^2 ≠ 0 by positivity)]

theorem monomial (a : ℝ) (h : ℕ) :
    evenExpansion (fun N => a / (N:ℝ)^(2*h)) (fun j => if j = h then a else 0) := by
  induction h with
  | zero => simpa using const a
  | succ k ih =>
    have e : (fun j : ℕ => if j = 0 then (0:ℝ) else if j-1 = k then a else 0) =
        (fun j => if j = k+1 then a else 0) := by
      funext j
      split_ifs <;> first | rfl | omega
    have p := lower ih
    rw [e] at p
    refine congr ?_ p
    filter_upwards with N
    rw [Nat.mul_add,mul_one,pow_add]
    ring

end
end Theory.PlanarRates
