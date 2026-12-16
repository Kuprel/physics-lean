import FromAxioms.ParallelSegment

/-! ## Multiplication of the segment expansions in path order -/

namespace FromAxioms.NormalCoordinates
noncomputable section
open Filter Topology Asymptotics Metric Set
open scoped ContDiff
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

omit [NormedAlgebra ℝ A] in
theorem bounded {f : ℝ → A} {a : A} (h : Tendsto f (𝓝 0) (𝓝 a)) :
    f =O[𝓝 0] (fun _ => (1:ℝ)) := (isBigO_one_iff ℝ).mpr h.norm.isBoundedUnder_le

theorem Expansion.limit {f : ℝ → A} {x y : A} (h : Expansion f x y) :
    Tendsto f (𝓝 0) (𝓝 1) := by
  unfold Expansion at h
  have h₁ := h.trans_tendsto (by simpa using!
    ((continuous_id.norm.pow 3 : Continuous (fun t : ℝ => ‖t‖^3)).tendsto 0))
  have h₂ : Tendsto (fun t : ℝ => 1 + t • x + t^2 • y) (𝓝 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => 1 + t • x + t^2 • y) by fun_prop).tendsto 0
  simpa using h₁.add h₂

theorem Expansion.mul {f g : ℝ → A} {a b c d : A} (hf : Expansion f a b) (hg : Expansion g c d) :
    Expansion (fun t => f t * g t) (a+c) (b+d+a*c) := by
  have hg' := bounded hg.limit
  have hp := bounded ((show Continuous (fun t : ℝ => 1 + t • a + t^2 • b) by fun_prop).tendsto 0)
  have hb := bounded ((show Continuous (fun t : ℝ => a*d + b*c + t • (b*d)) by fun_prop).tendsto 0)
  have ht := (isBigO_refl (fun t : ℝ => t^3) (𝓝 0)).norm_right.smul hb
  unfold Expansion at *
  simp only [smul_eq_mul,norm_pow,mul_one] at ht
  have h₁ := hf.mul hg'
  have h₂ := hp.mul hg
  simp only [mul_one,one_mul] at h₁ h₂
  apply ((h₁.add h₂).add ht).congr_left
  intro t
  simp only [sub_mul,mul_sub,add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm]
  module


end
end FromAxioms.NormalCoordinates

/-!
# Curvature from an oriented small loop

Work in any smooth coordinate system centered at zero. The side
starting at sX with tangent Y solves the parallel transport equation
along t ↦ sX+tY. On the square both s and the final t equal ε.
-/

namespace FromAxioms.NormalCoordinates
noncomputable section
open Filter Topology Asymptotics
open scoped ContDiff
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {Γ : V → V →L[ℝ] A}
abbrev Endomorphism (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

/-- With a general coefficient algebra this also covers gauge fibres
of a different dimension from the base and uniform families of loops. -/
def strength (Γ : V → V →L[ℝ] A) (X Y : V) : A :=
  fderiv ℝ Γ 0 X Y - fderiv ℝ Γ 0 Y X + (Γ 0 X * Γ 0 Y - Γ 0 Y * Γ 0 X)

theorem tangent_strength (Γ : V → V →L[ℝ] Endomorphism V) (X Y : V) :
    strength Γ X Y = curvature Γ X Y := rfl

def side (Γ : V → V →L[ℝ] A) (X Y : V) (z : Plane) :=
  Γ (z.1 • X + z.2 • Y) Y

theorem side_smooth (h : ContDiffAt ℝ 2 Γ 0) (X Y : V) :
    ContDiffAt ℝ 2 (side Γ X Y) 0 := by
  have he : ContDiffAt ℝ 2 (fun z : Plane => z.1 • X + z.2 • Y) 0 := by fun_prop
  have hd : ContDiffAt ℝ 2 Γ ((0:Plane).1 • X + (0:Plane).2 • Y) := by simpa using h
  exact (ContDiffAt.comp 0 (f := fun z : Plane => z.1 • X + z.2 • Y) hd he).clm_apply
    contDiffAt_const

theorem side_deriv (h : ContDiffAt ℝ 2 Γ 0) (X Y : V) (z : Plane) :
    fderiv ℝ (side Γ X Y) 0 z = fderiv ℝ Γ 0 (z.1 • X + z.2 • Y) Y := by
  have ha := ray_zero (f := side Γ X Y) ((side_smooth h X Y).differentiableAt (by decide)) z
  have hb := apply_const (ray_zero (f := Γ) (h.differentiableAt (by decide))
    (z.1 • X + z.2 • Y)) Y
  apply ha.unique
  apply hb.congr_of_eventuallyEq
  filter_upwards with t
  simp [side,smul_add,smul_smul]

def term (Γ : V → V →L[ℝ] A) (X Y : V) :=
  (1/2:ℝ) • (Γ 0 Y * Γ 0 Y - fderiv ℝ Γ 0 Y Y) - fderiv ℝ Γ 0 X Y

theorem side_expansion (h : ContDiffAt ℝ 2 Γ 0) {X Y : V} {F : Plane → A}
    (hf : Solves (side Γ X Y) F) :
    Expansion (fun t => F (t,t)) (-(Γ 0 Y)) (term Γ X Y) := by
  have he := hf.endpoint (side_smooth h X Y)
  have hz : side Γ X Y 0 = Γ 0 Y := by simp [side]
  simpa only [timeJet,startJet,hz,side_deriv h,firstAxis,secondAxis,one_smul,
    zero_smul,add_zero,zero_add,term] using he


/-- A positive traversal is X, then Y, then -X, then -Y. -/
structure Square (Γ : V → V →L[ℝ] A) (X Y : V) where
  a : Plane → A
  b : Plane → A
  c : Plane → A
  d : Plane → A
  ha : Solves (side Γ 0 X) a
  hb : Solves (side Γ X Y) b
  hc : Solves (side Γ (X+Y) (-X)) c
  hd : Solves (side Γ Y (-Y)) d

variable {X Y : V}

def Square.loop (s : Square Γ X Y) (ε : ℝ) :=
  (s.d (ε,ε) * s.c (ε,ε)) * (s.b (ε,ε) * s.a (ε,ε))

theorem square_exists [CompleteSpace A] (h : ContDiffAt ℝ 2 Γ 0) (X Y : V) :
    Nonempty (Square Γ X Y) := by
  have he (x y : V) := exists_solution ((side_smooth h x y).of_le (by decide : (1:ℕ∞ω) ≤ 2))
  obtain ⟨a,ha⟩ := he 0 X
  obtain ⟨b,hb⟩ := he X Y
  obtain ⟨c,hc⟩ := he (X+Y) (-X)
  obtain ⟨d,hd⟩ := he Y (-Y)
  exact ⟨⟨a,b,c,d,ha,hb,hc,hd⟩⟩

theorem Square.coefficients (s : Square Γ X Y) (h : ContDiffAt ℝ 2 Γ 0) :
    Expansion s.loop 0 (-strength Γ X Y) := by
  have he := ((side_expansion h s.hd).mul (side_expansion h s.hc)).mul
    ((side_expansion h s.hb).mul (side_expansion h s.ha))
  have heq : strength Γ X Y = fderiv ℝ Γ 0 X Y - fderiv ℝ Γ 0 Y X +
      (Γ 0 X * Γ 0 Y - Γ 0 Y * Γ 0 X) := rfl
  rw [heq]
  convert he using 1
  · rfl
  · rw [map_neg,map_neg]
    abel
  · simp only [term,map_neg,map_zero,map_add,neg_apply,zero_apply,add_apply,
      neg_neg,neg_mul,mul_neg,add_mul,mul_add]
    module

/-- On every sufficiently small coordinate square, the holonomy
is I - ε² R(X,Y) with a cubic remainder in operator norm. -/
theorem holonomy (s : Square Γ X Y) (h : ContDiffAt ℝ 2 Γ 0) :
    (fun ε : ℝ => s.loop ε - (1 - ε^2 • strength Γ X Y)) =O[𝓝 0] (fun ε => ‖ε‖^3) := by
  simpa only [Expansion,smul_zero,add_zero,smul_neg,← sub_eq_add_neg] using s.coefficients h

theorem parallel_transport_square [CompleteSpace A] (h : ContDiffAt ℝ 2 Γ 0) (X Y : V) :
    ∃ s : Square Γ X Y,
      (fun ε : ℝ => s.loop ε - (1 - ε^2 • strength Γ X Y)) =O[𝓝 0] (fun ε => ‖ε‖^3) := by
  obtain ⟨s⟩ := square_exists h X Y
  exact ⟨s,holonomy s h⟩


end
end FromAxioms.NormalCoordinates
