import math.MaxwellFrame

/-!
# Equivalence of the component and spacetime Maxwell equations

The divergence constraints give the all-spatial closedness equation
and the temporal source equation. The other six equations give the
remaining directions. Multilinearity extends the result to arbitrary
vectors, so the radial homotopy constructs an actual potential.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded MaxwellPotential Poynting Matrix Set
open scoped ContDiff

abbrev Three := Event →L[ℝ] Event →L[ℝ] Event →L[ℝ] ℝ

def cyclicSum (D : Three) (u v w : Event) := D u v w + D v w u + D w u v

theorem cyclic_base (D : Three)
    (h : ∀ i k l, cyclicSum D (base i) (base k) (base l) = 0)
    (u v w : Event) : cyclicSum D u v w = 0 := by
  refine base_zero (fun a => cyclicSum D a v w)
    (by intros; simp [cyclicSum]; ring) (by intros; simp [cyclicSum,mul_add]) ?_ u
  intro i
  refine base_zero (fun a => cyclicSum D (base i) a w)
    (by intros; simp [cyclicSum]; ring) (by intros; simp [cyclicSum,mul_add]) ?_ v
  intro k
  exact base_zero (fun a => cyclicSum D (base i) (base k) a)
    (by intros; simp [cyclicSum]; ring) (by intros; simp [cyclicSum,mul_add]) (h i k) w

def table (E B : Field) : Matrix (Fin 4) (Fin 4) Scalar :=
  !![0, E 0, E 1, E 2;
    -E 0, 0, -B 2, B 1;
    -E 1, B 2, 0, -B 0;
    -E 2, -B 1, B 0, 0]

theorem frame_table (E B : Field) (i k : Fin 4) :
    entries (form E B) (base i) (base k) = table E B i k := by
  rw [entry]
  fin_cases i <;> fin_cases k <;> rfl

variable {E B : Field} {J : Covector}

theorem div_xyz (V : Field) (x) :
    div V x = dir X (V 0) x + dir Y (V 1) x + dir Z (V 2) x := by
  rw [div_at,Fin.sum_univ_three,x_axis,y_axis,z_axis]

set_option maxHeartbeats 1600000 in
theorem frame_closed (h : MaxwellLaws E B (current J) (charge J)) (u v w) :
    dir u (entries (form E B) v w) + dir v (entries (form E B) w u) +
    dir w (entries (form E B) u v) = 0 := by
  funext x
  have hf := form_smooth h.e h.b
  simp only [Pi.add_apply,Pi.zero_apply,entry_dir hf]
  apply cyclic_base (fderiv ℝ (form E B) x) _ u v w
  intro i k l
  have hd := congrFun h.magnetic_flux x
  rw [div_xyz,Pi.zero_apply] at hd
  simp only [cyclicSum,← entry_dir hf,frame_table]
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [base,table,dir_null,dir_opp,h.faraday,rot,x_axis,y_axis,z_axis] <;>
    linarith only [hd]

theorem frame_source (h : MaxwellLaws E B (current J) (charge J)) (v) :
    traceM (fun u => dir u (entries (form E B) u v)) = component J v := by
  funext x
  have hf := form_smooth h.e h.b
  have d := congrFun h.electric_flux x
  rw [div_xyz,charge] at d
  have a (i) : dir T (E i) x = rot B i x + component J (axis i) x := by
    simpa [current,sub_eq_add_neg] using h.ampere x i
  apply sub_eq_zero.mp
  simp only [traceM,Pi.sub_apply,entry_dir hf,component]
  refine base_zero (fun y => fderiv ℝ (form E B) x T T y - fderiv ℝ (form E B) x X X y -
    fderiv ℝ (form E B) x Y Y y - fderiv ℝ (form E B) x Z Z y - J x y)
    (by intros; simp; ring) (by intros; simp [mul_sub]) ?_ v
  intro i
  simp only [← entry_dir hf,show T = base 0 from rfl,show X = base 1 from rfl,
    show Y = base 2 from rfl,show Z = base 3 from rfl,frame_table]
  simp only [component] at d
  fin_cases i <;>
    simp [base,table,dir_null,dir_opp,a,rot,component,x_axis,y_axis,z_axis] <;>
    linarith only [d]

theorem from_components (h : MaxwellLaws E B (current J) (charge J)) :
    FieldLaws (entries (form E B)) J where
  regular := entries_smooth (form_smooth h.e h.b)
  skew u v := funext fun x => form_skew E B x u v
  closed := frame_closed h
  source := frame_source h

theorem spacetime_iff (hj : ContDiff ℝ ∞ J) :
    FieldLaws (entries (form E B)) J ↔ MaxwellLaws E B (current J) (charge J) := by
  refine ⟨fun h => ?_, from_components⟩
  simpa only [electric_form,magnetic_form] using all_four h hj

theorem form_closed (h : MaxwellLaws E B (current J) (charge J)) :
    Closed univ (form E B) where
  smooth := (form_smooth h.e h.b).contDiffOn
  skew x _ := form_skew E B x
  cyclic x _ u v w := by
    have he := congrFun ((from_components h).cyclic w u v) x
    simpa only [Pi.sub_apply,entry_dir (form_smooth h.e h.b)] using he.symm

/-- A global potential at any choice of base point. -/
theorem radial_strength (h : MaxwellLaws E B (current J) (charge J)) (a : Event) :
    ContDiff ℝ ∞ (radial (form E B) a) ∧ strength (radial (form E B) a) = entries (form E B) := by
  obtain ⟨ha,hc⟩ := radial_potential isOpen_univ ((convex_univ (𝕜 := ℝ)).starConvex (mem_univ a))
    (form_closed h)
  have hr := contDiffOn_univ.mp ha
  refine ⟨hr,?_⟩
  funext u v x
  rw [strength_eq_curl hr]
  exact hc x (mem_univ x) u v

theorem radial_maxwell (h : MaxwellLaws E B (current J) (charge J)) (a : Event) :
    Retarded.Maxwell (radial (form E B) a) J := by
  unfold Retarded.Maxwell
  rw [(radial_strength h a).2]
  exact frame_source h

end
end Theory.Electrodynamics
