import math.EventSpike

/-!
# A full interval of heights and a half-line of derivatives

All constraints are linear in the optical multiplier. A small
multiple of one invisible change can be added to a spike of
arbitrary slope. The allowed interval of heights can shrink
when more measurements are imposed.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

variable {ι κ : Type*} {k : ι → Kernel} {s : κ → ℝ} {R : ℝ}

theorem Silent.add {f g : jets R} (a : Silent k s f) (b : Silent k s g) :
    Silent k s (f+g) := by
  refine ⟨fun i => ?_,fun i v => ?_⟩
  · rw [map_add,a.1,b.1,add_zero]
  change f.val (s i) + g.val (s i) = 0
  rw [a.2 i v,b.2 i v,add_zero]

variable [Fintype ι] [Fintype κ] (R : ℝ) (k : ι → Kernel) (s : κ → ℝ)

theorem adjust {δ : ℝ} (d : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, |x| < η →
      ∃ f : jets R, Silent k s f ∧ f.val R = (x,0) ∧
        ∀ r, |(f.val r).1| < δ ∧ |(f.val r).2| < δ := by
  obtain ⟨f,u,y,_⟩ := raise R k s zero_le_one d
  have p := norm_nonneg (onWindow R f)
  refine ⟨δ/(‖onWindow R f‖+1),by positivity,fun x h => ⟨x • f,u.smul x,?_,fun r => ?_⟩⟩
  · change x • f.val R = _
    simp [y]
  change |x*(f.val r).1| < δ ∧ |x*(f.val r).2| < δ
  rw [abs_mul,abs_mul]
  have e := (lt_div_iff₀ (by positivity)).mp h
  have m := control f r
  exact ⟨(mul_le_mul_of_nonneg_left (m.1.trans (le_add_of_nonneg_right zero_le_one))
    (abs_nonneg x)).trans_lt e,(mul_le_mul_of_nonneg_left
    (m.2.trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg x)).trans_lt e⟩

theorem joint {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, |x| < η → ∀ A : ℝ, 0 ≤ A →
      ∃ f : jets R, Silent k s f ∧ f.val R = (x,A) ∧
        ∀ r, |(f.val r).1| < δ ∧ -ε < (f.val r).2 := by
  obtain ⟨η,m,v⟩ := adjust R k s (lt_min (half_pos d) (half_pos e))
  refine ⟨η,m,fun x b A p => ?_⟩
  obtain ⟨f,u,y,h⟩ := v x b
  have l (r : ℝ) : |(f.val r).1| < δ/2 ∧ -(ε/2) < (f.val r).2 :=
    ⟨(h r).1.trans_le (min_le_left _ _),
      (abs_lt.mp ((h r).2.trans_le (min_le_right _ _))).1⟩
  rcases p.eq_or_lt with z|z
  · subst A
    exact ⟨f,u,y,fun r => ⟨(l r).1.trans (half_lt_self d),by linarith only [e,(l r).2]⟩⟩
  obtain ⟨g,w,j,a⟩ := spike R k s z (half_pos d) (half_pos e)
  refine ⟨f+g,u.add w,?_,fun r => ?_⟩
  · change f.val R + g.val R = _
    simp [y,j]
  change |(f.val r).1+(g.val r).1| < δ ∧ -ε < (f.val r).2+(g.val r).2
  exact ⟨(abs_add_le _ _).trans_lt (by linarith only [(l r).1,(a r).1]),
    by linarith only [(l r).2,(a r).2]⟩

end
end Theory.EventGeometry.Spherical.Radial.Perturb
