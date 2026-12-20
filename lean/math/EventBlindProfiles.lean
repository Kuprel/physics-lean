import math.EventNarrowBump

/-!
# A change of height or of slope invisible to finitely many readings

The height can be made arbitrarily large with an arbitrarily small
negative excursion. A unit change in slope can be hidden with a
uniform derivative bound and an arbitrarily small change in value.
Both constructions preserve prescribed first jets elsewhere.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def Silent {R : ℝ} (k : ι → Kernel) (s : κ → ℝ) (f : jets R) :=
  (∀ i, (k i).read R f = 0) ∧ ∀ i, s i ≠ R → f.val (s i) = 0

omit [Fintype ι] [Fintype κ] in
theorem Silent.smul {k : ι → Kernel} {s : κ → ℝ} {R : ℝ} {f : jets R}
    (h : Silent k s f) (c : ℝ) : Silent k s (c • f) := by
  refine ⟨fun i => ?_,fun i v => ?_⟩
  · rw [map_smul,h.1,smul_zero]
  change c • f.val (s i) = 0
  rw [h.2 i v,smul_zero]

variable (R : ℝ) (k : ι → Kernel) (s : κ → ℝ)

theorem raise {A δ : ℝ} (a : 0 ≤ A) (d : 0 < δ) :
    ∃ f : jets R, Silent k s f ∧ f.val R = (A,0) ∧
      ∀ r, -δ < (f.val r).1 ∧ (f.val r).1 < A+δ := by
  have v (n : ℕ) (r : ℝ) : ((bump R A 0 n).val r).1 ∈ Icc 0 A := by
    change (raw R A 0 n r).1 ∈ _
    simp only [raw,zero_mul,add_zero]
    exact ⟨mul_nonneg a (height _).1,mul_le_of_le_one_right a (height _).2⟩
  have t := vanish k s (u:=bump R A 0) (M:=A) (fun n r => by
    rw [abs_of_nonneg (v n r).1]; exact (v n r).2)
    (shrinks R A 0) (center R A 0) d
  obtain ⟨n,f,u,x,j,h⟩ := t.exists
  refine ⟨f,⟨u,j⟩,x,fun r => ?_⟩
  obtain ⟨m,l⟩ := v n r
  obtain ⟨y,z⟩ := abs_lt.mp (h r).1
  constructor <;> linarith

omit [Fintype ι] [Fintype κ] in
theorem unit_bound (n : ℕ) (r : ℝ) :
    scale n * |((bump R 0 1 n).val r).1| ≤ 1 ∧ |((bump R 0 1 n).val r).2| ≤ 5 := by
  let t := scale n*(r-R)
  change scale n * |(raw R 0 1 n r).1| ≤ 1 ∧ |(raw R 0 1 n r).2| ≤ 5
  simp only [raw,one_mul,zero_add]
  have w : 0 < scale n := by unfold scale; positivity
  have l : (r-R)*(slope t*scale n) = t*slope t := by unfold t; ring
  change scale n * |(r-R)*peak t| ≤ 1 ∧ |peak t + (r-R)*(slope t*scale n)| ≤ 5
  rw [l,abs_mul,← mul_assoc,← abs_of_pos w,← abs_mul,abs_of_nonneg (height t).1]
  refine ⟨?_,(abs_add_le _ _).trans ?_⟩
  · rcases le_total 1 |t| with h|h
    · change |t| * peak t ≤ 1
      rw [(edge t h).1,mul_zero]
      exact zero_le_one
    exact mul_le_one₀ h (height t).1 (height t).2
  rw [abs_of_nonneg (height t).1]
  linarith only [(height t).2,slope_bound t]

theorem tilt {δ : ℝ} (d : 0 < δ) :
    ∃ f : jets R, Silent k s f ∧ f.val R = (0,1) ∧
      ∀ r, |(f.val r).1| < δ ∧ |(f.val r).2| < 6 := by
  have b (n : ℕ) (r : ℝ) : |((bump R 0 1 n).val r).1| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ scale n by unfold scale; simp)).trans
      (unit_bound R n r).1
  have h := vanish k s b (shrinks R 0 1) (center R 0 1)
    (lt_min (by norm_num : (0:ℝ) < 1) (half_pos d))
  obtain ⟨n,x,f,u,y,j,g⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(δ/2)))).and h).exists
  have v : 1 ≤ scale n * (δ/2) := (div_le_iff₀ (half_pos d)).mp
    (le_trans x (le_add_of_nonneg_right zero_le_one))
  have p : 0 < scale n := by unfold scale; positivity
  refine ⟨f,⟨u,j⟩,y,fun r => ?_⟩
  have e := (mul_le_mul_iff_right₀ p).mp ((unit_bound R n r).1.trans v)
  have w := (unit_bound R n r).2
  have a := abs_lt.mp (lt_of_lt_of_le (g r).1 (min_le_right _ _))
  have z := abs_lt.mp (lt_of_lt_of_le (g r).2 (min_le_left _ _))
  exact ⟨abs_lt.mpr (by constructor <;> linarith only [a,abs_le.mp e]),
    abs_lt.mpr (by constructor <;> linarith only [z,abs_le.mp w])⟩

end
end Theory.EventGeometry.Spherical.Radial.Perturb
