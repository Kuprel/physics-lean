import math.MaxwellTensor

/-!
# From electric and magnetic components to a smooth two-form

Package the six functions as a continuous alternating bilinear form at
each event. Evaluating it recovers the six inputs. Conversely, equality
of the six components suffices for equality of two alternating forms.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded MaxwellPotential Poynting Matrix
open scoped ContDiff

def base : Fin 4 → Event := ![T,X,Y,Z]

def coord : Fin 4 → Event →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ Space)
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ Space))

theorem dual (i k : Fin 4) : coord i (base k) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> rfl

theorem base_decomposition (u : Event) :
    u = u.1 • T + u.2 0 • X + u.2 1 • Y + u.2 2 • Z := by
  ext i <;> first | (fin_cases i <;> simp [T,X,Y,Z]) | simp [T,X,Y,Z]

theorem base_zero (f : Event → ℝ)
    (ha : ∀ u v, f (u+v) = f u + f v)
    (hs : ∀ r : ℝ, ∀ u, f (r • u) = r * f u)
    (h : ∀ i, f (base i) = 0) (u : Event) : f u = 0 := by
  have ht : f T = 0 := h 0
  have hx : f X = 0 := h 1
  have hy : f Y = 0 := h 2
  have hz : f Z = 0 := h 3
  rw [base_decomposition u]
  simp only [ha,hs,ht,hx,hy,hz,mul_zero,add_zero]

def form (E B : Field) : Two Event := fun x =>
  ∑ i, ∑ k, fieldForm E B x i k • (coord i).smulRight (coord k)

def entries (F : Two Event) : TwoField := fun u v x => F x u v

variable {E B : Field} {F G : Two Event}

theorem smooth_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Scalar}
    (h : ContDiff ℝ ∞ f) (v : V) : ContDiff ℝ ∞ (fun x => f x • v) :=
  h.smul contDiff_const

theorem form_smooth (he : Regular E) (hb : Regular B) :
    ContDiff ℝ ∞ (form E B) := by
  have hf (i k : Fin 4) : ContDiff ℝ ∞ (fun x => fieldForm E B x i k) := by
    fin_cases i <;> fin_cases k <;> simp [fieldForm] <;>
      first | exact contDiff_const | exact he _ | exact hb _ | exact (he _).neg | exact (hb _).neg
  unfold form
  refine ContDiff.sum fun i _ => ContDiff.sum fun k _ => ?_
  exact smooth_scale (V := Event →L[ℝ] Event →L[ℝ] ℝ) (hf i k)
    ((coord i).smulRight (coord k))

theorem entry (E B : Field) (i k : Fin 4) :
    entries (form E B) (base i) (base k) = fun x => fieldForm E B x i k := by
  funext x
  simp [entries,form,dual,ContinuousLinearMap.smulRight_apply,ite_smul]

theorem axis_base (j : Fin 3) : axis j = base j.succ := by
  fin_cases j
  · exact x_axis
  · exact y_axis
  · exact z_axis

theorem electric_form (E B : Field) : electric (entries (form E B)) = E := by
  funext i
  rw [electric,axis_base,show T = base 0 from rfl,entry]
  fin_cases i <;> rfl

theorem magnetic_form (E B : Field) : magnetic (entries (form E B)) = B := by
  funext i
  rw [magnetic,axis_base,axis_base,entry]
  fin_cases i <;> rfl

theorem base_bilinear_zero (A : Event →L[ℝ] Event →L[ℝ] ℝ)
    (h : ∀ i k, A (base i) (base k) = 0) (u v : Event) : A u v = 0 := by
  refine base_zero (fun a => A a v) (by simp) (by simp) ?_ u
  intro i
  exact base_zero (A (base i)) (by simp) (by simp) (h i) v

theorem form_skew (E B : Field) (x u v : Event) : form E B x u v = -form E B x v u := by
  apply eq_neg_of_add_eq_zero_left
  change (form E B x + (form E B x).flip) u v = 0
  apply base_bilinear_zero
  intro i k
  change entries (form E B) (base i) (base k) x +
    entries (form E B) (base k) (base i) x = 0
  rw [entry,entry]
  exact add_eq_zero_iff_eq_neg.mpr (congrArg (fun M => M k i) (field_skew E B x))

theorem entries_smooth (h : ContDiff ℝ ∞ F) (u v) : ContDiff ℝ ∞ (entries F u v) :=
  (h.clm_apply contDiff_const).clm_apply contDiff_const

theorem entry_dir (h : ContDiff ℝ ∞ F) (u v w x : Event) :
    dir u (entries F v w) x = fderiv ℝ F x u v w := by
  have hd := (((h.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x))
  unfold dir entries
  rw [hd.fderiv]
  simp

/-- Reconstruct any alternating bilinear field from its six readings. -/
theorem form_entries (hs : ∀ x u v, F x u v = -F x v u) :
    form (electric (entries F)) (magnetic (entries F)) = F := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  apply sub_eq_zero.mp
  change (form (electric (entries F)) (magnetic (entries F)) x - F x) u v = 0
  refine base_bilinear_zero _ ?_ u v
  have hz (a : Event) : F x a a = 0 := eq_zero_of_neg_eq (hs x a a).symm
  intro i k
  change entries (form (electric (entries F)) (magnetic (entries F))) (base i) (base k) x - F x (base i) (base k) = 0
  rw [entry]
  apply sub_eq_zero.mpr
  fin_cases i <;> fin_cases k <;>
    simp [fieldForm,electric,magnetic,entries,base,x_axis,y_axis,z_axis,hz] <;>
    exact (hs x _ _).symm

end
end Theory.Electrodynamics
