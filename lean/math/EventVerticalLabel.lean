import math.EventTwoClockArea

/-!
# Using the inverse vertical tide as a label

For squared radius x outside the photon sphere the inverse vertical
tide is z = F/A − x. It is strictly increasing from zero to infinity.
Its derivative is positive even at the photon sphere.
-/
namespace Theory.EventGeometry.Spherical.Exterior
noncomputable section
open Real Set Filter Topology

variable (G : Exterior) {x y t : ℝ}

def label (x : ℝ) := G.F x / G.A x - x
def gradient (x : ℝ) := -(G.F x * G.J x) / G.A x^2

theorem label_eq (b : G.p ≤ x) : G.label x = G.Q x / G.A x := by
  have k := G.rising _ (G.hp.le.trans b)
  rw [label,Q,sub_div,mul_div_cancel_right₀ _ k.ne']

theorem label_zero : G.label G.p = 0 := by
  rw [G.label_eq le_rfl,Q,G.photon,sub_self,zero_div]

theorem grad (b : G.p ≤ x) : HasDerivAt G.label (G.gradient x) x := by
  have v := G.hp.le.trans b
  have j := G.rising _ v
  apply (((G.first _ v).div (G.second _ v) j.ne').sub (hasDerivAt_id' x)).congr_deriv
  rw [gradient]
  field_simp
  ring

theorem bright (b : G.p ≤ x) : 0 < G.F x := by
  rcases b.eq_or_lt with rfl|k
  · rw [G.photon]; exact mul_pos G.p_pos (G.rising _ G.hp.le)
  · exact (G.site x k).lapse_pos

theorem grad_pos (b : G.p ≤ x) : 0 < G.gradient x :=
  div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (G.bright b)
    (G.falling _ (G.hp.le.trans b)))) (sq_pos_of_pos (G.rising _ (G.hp.le.trans b)))

theorem labels : StrictMonoOn G.label (Ici G.p) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x h => (G.grad h).continuousAt.continuousWithinAt
  intro x h
  have b : G.p ≤ x := interior_subset h
  rw [(G.grad b).deriv]
  exact G.grad_pos b

theorem label_pos (b : G.p < x) : 0 < G.label x :=
  G.label_zero.symm.trans_lt (G.labels (mem_Ici.mpr le_rfl) b.le b)

theorem beyond (v : 0 < t) : ∃ x, G.p < x ∧ t < G.label x := by
  let x := G.p + (G.p+t)/G.F G.p
  have m := G.bright le_rfl
  have l : 0 < G.p+t := add_pos G.p_pos v
  have b : G.p < x := lt_add_of_pos_right _ (div_pos l m)
  have k := G.rising _ (G.hp.trans b).le
  have w : x * G.A x < 1 := by
    have a := G.intercept_pos b
    rw [Q] at a
    exact (sub_pos.mp a).trans_le (G.bounded _ (G.hp.trans b).le)
  have q : G.p+t < x * G.F G.p := by
    unfold x
    rw [add_mul,div_mul_cancel₀ _ m.ne']
    exact lt_add_of_pos_left _ (mul_pos G.p_pos m)
  have u := (G.strict_support G.hp.le b).2
  rw [line] at u
  refine ⟨x,b,?_⟩
  rw [G.label_eq b.le,lt_div_iff₀ k]
  linarith only [mul_lt_mul_of_pos_right q k,mul_lt_mul_of_pos_right w m,u]

theorem unlabel (v : 0 < t) : ∃ x > G.p, G.label x = t := by
  obtain ⟨y,b,k⟩ := G.beyond v
  obtain ⟨x,p,g⟩ := intermediate_value_Ioo b.le (f:=G.label)
    (fun _ q => (G.grad q.1).continuousAt.continuousWithinAt)
    (show t ∈ Ioo (G.label G.p) (G.label y) by rw [G.label_zero]; exact ⟨v,k⟩)
  exact ⟨x,p.1,g⟩

def inverseLabel (t : ℝ) := sInf {x | G.p < x ∧ G.label x = t}

theorem at_label (b : G.p < x) : G.inverseLabel (G.label x) = x := by
  have e : {y | G.p < y ∧ G.label y = G.label x} = {x} := by
    ext y
    exact ⟨fun w => G.labels.injOn w.1.le b.le w.2,
      fun p => by rw [show y = x from p]; exact ⟨b,rfl⟩⟩
  rw [inverseLabel,e,csInf_singleton]

theorem inverse_values (v : 0 < t) :
    G.p < G.inverseLabel t ∧ G.label (G.inverseLabel t) = t := by
  obtain ⟨x,b,rfl⟩ := G.unlabel v
  rw [G.at_label b]
  exact ⟨b,rfl⟩

theorem inverse_strict : StrictMonoOn G.inverseLabel (Ioi 0) := by
  intro s a t b h
  obtain ⟨i,k⟩ := G.inverse_values a
  obtain ⟨j,m⟩ := G.inverse_values b
  rwa [← G.labels.lt_iff_lt i.le j.le,k,m]

theorem inverse_cont (v : 0 < t) : ContinuousAt G.inverseLabel t := by
  apply G.inverse_strict.continuousAt_of_image_mem_nhds (Ioi_mem_nhds v)
  apply mem_of_superset (Ioi_mem_nhds (G.inverse_values v).1)
  exact fun x b => ⟨_,G.label_pos b,G.at_label b⟩

theorem inverse_deriv (v : 0 < t) :
    HasDerivAt G.inverseLabel (G.gradient (G.inverseLabel t))⁻¹ t := by
  have p := (G.inverse_values v).1.le
  apply (G.grad p).of_local_left_inverse (G.inverse_cont v) (G.grad_pos p).ne'
  filter_upwards [lt_mem_nhds v] with u w
  exact (G.inverse_values w).2

/-- Derivative of the tide label with respect to log squared radius. -/
def speed (t : ℝ) := G.inverseLabel t * G.gradient (G.inverseLabel t)

theorem speed_pos (v : 0 < t) : 0 < G.speed t :=
  mul_pos (G.p_pos.trans (G.inverse_values v).1) (G.grad_pos (G.inverse_values v).1.le)

theorem speed_at (b : G.p < x) : G.speed (G.label x) = x * G.gradient x := by
  rw [speed,G.at_label b]

theorem smooth_speed (s : ContinuousOn G.J (Ioi G.p)) (v : 0 < t) :
    ContinuousAt G.speed t := by
  have b : G.p < G.inverseLabel t := (G.inverse_values v).1
  have w := (G.hp.trans b).le
  have j := ((G.first _ w).continuousAt.mul (s.continuousAt (Ioi_mem_nhds b))).neg
  have k := j.div ((G.second _ w).continuousAt.pow 2) (pow_ne_zero _ (G.rising _ w).ne')
  exact (G.inverse_cont v).mul (k.comp (G.inverse_cont v))

end
end Theory.EventGeometry.Spherical.Exterior
