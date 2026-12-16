import FromAxioms.CausalPulses

/-!
# A20 alone fixes the speed bound in the Lorentz frame model

This implication uses the full collection of continuous inertial
boosts of the specified geometry. It would fail for arbitrary time
and distance data, where A20 and A21 are independent predicates.
-/
namespace FromAxioms.OrderSpeed
open ObserverAction CausalPulses SourceNode
open scoped NNReal
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A single boost sends a spacelike event in the nonnegative time
half-space strictly into the past. -/
theorem reversed (p : Event X) (hp : 0 ≤ p.1) (sp : p.1 < ‖p.2‖) :
    ∃ L : Frame X, (L.val p).1 < 0 := by
  have hx := hp.trans_lt sp
  let v := ‖p.2‖⁻¹ • p.2
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']
  have eq : inner ℝ v p.2 = ‖p.2‖ := by
    unfold v
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hx.ne']
  have hs : p.1^2 < ‖p.2‖^2 := by nlinarith
  let d := Real.sqrt (3*(‖p.2‖^2-p.1^2))
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  let g := (2*‖p.2‖+p.1)/d
  let a := -(‖p.2‖+2*p.1)/d
  have hg : 0 < g := div_pos (by linarith) hd
  have he : g^2-a^2 = 1 := by
    unfold g a
    rw [div_pow,div_pow,← sub_div,div_eq_iff (by positivity),one_mul]
    unfold d
    rw [Real.sq_sqrt (by linarith)]
    ring
  refine ⟨⟨_,allowed hv hg he⟩,?_⟩
  change g*p.1 + a*inner ℝ v p.2 < 0
  rw [eq]
  unfold g a
  field_simp
  linarith

variable {Link : Type*} (src dst : Link → Event X)

theorem bound (a20 : A20 (elapsed src dst)) :
    ∀ i l, (distance src dst i l : ℝ) ≤ elapsed src dst i l := by
  intro i l
  let p := dst l - src l
  let idFrame : Frame X := ⟨LinearMap.id,fun _ => LinearMap.id,fun _ => continuous_const,
    rfl,rfl,fun _ => ⟨Function.bijective_id,fun _ => rfl⟩⟩
  have time : 0 ≤ p.1 := a20 idFrame l
  have cone : ‖p.2‖ ≤ p.1 := by
    by_contra! sp
    obtain ⟨L,h⟩ := reversed p time sp
    exact h.not_ge (a20 L l)
  have invariant : interval (i.val p) = interval p := by
    obtain ⟨path,_,_,last,h⟩ := i.property
    rw [← last]
    exact (h 1).2 p
  have pos : 0 ≤ (i.val p).1 := a20 i l
  change ‖(i.val p).2‖ ≤ (i.val p).1
  unfold interval at invariant
  nlinarith [norm_nonneg p.2,norm_nonneg (i.val p).2]

theorem finite_speed (a20 : A20 (elapsed src dst)) :
    A21 (elapsed src dst) (distance src dst) := by
  refine ⟨1,one_pos,fun i l => ?_⟩
  rw [one_mul,abs_of_nonneg (a20 i l)]
  exact bound src dst a20 i l

/-- Conversely, A21 with arbitrary positive speed excludes any
spacelike link, including links of reversed orientation. -/
theorem nonspacelike (a21 : A21 (elapsed src dst) (distance src dst)) (l : Link) :
    0 ≤ interval (dst l - src l) := by
  by_contra! sp
  obtain ⟨L,time,pos⟩ := simultaneous _ sp
  obtain ⟨_,_,h⟩ := a21
  have hd := h L l
  rw [elapsed,time,abs_zero,mul_zero] at hd
  exact pos.not_ge hd

/-- With only one frame and arbitrary data, forward time does not
imply a finite speed. -/
theorem free_data : A20 (fun _ _ : Unit => 0) ∧
    ¬ A21 (fun _ _ : Unit => 0) (fun _ _ => 1) := by
  refine ⟨fun _ _ => le_rfl,?_⟩
  rintro ⟨c,_,h⟩
  have hh := h () ()
  norm_num at hh

end
end FromAxioms.OrderSpeed
