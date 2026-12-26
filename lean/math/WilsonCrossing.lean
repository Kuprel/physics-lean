import math.WilsonDiffusion

/-!
# Existence of a negative spatial increment

The centered time-time response is a radial derivative in the spatial
variable. A second antiderivative reveals a sign change on a linear
spatial scale. No strictly positive limiting mass is assumed.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant
noncomputable section
open Set Filter Topology Real

def radius (t s : ℝ) := sqrt (t^2+s^2)

theorem radius_pos {t : ℝ} (p : 0 < t) (s : ℝ) : 0 < radius t s := by
  unfold radius
  positivity

theorem radius_sq (t s : ℝ) : radius t s ^ 2 = t^2+s^2 :=
  sq_sqrt (by positivity)

theorem radius_diff {t : ℝ} (p : 0 < t) (s : ℝ) :
    HasDerivAt (radius t) (s / radius t s) s := by
  have a := (((hasDerivAt_id' s).pow 2).const_add (t^2)).sqrt (show t^2+s^2 ≠ 0 by positivity)
  convert a using 1 <;> try rfl
  norm_num [radius]
  ring

namespace Data

variable (A : Data) {t s : ℝ}

def field (t s : ℝ) := A.Y (radius t s)
def first (t s : ℝ) := -A.X (radius t s) * (s / radius t s)
def curvature (t s : ℝ) :=
  let r := radius t s
  (A.second r * s^2 - A.X r / r * t^2) / r^2

theorem field_diff (p : 0 < t) (s : ℝ) :
    HasDerivAt (A.field t) (A.first t s) s :=
  (A.dy _ (radius_pos p s)).comp s (radius_diff p s)

theorem first_diff (p : 0 < t) (s : ℝ) :
    HasDerivAt (A.first t) (A.curvature t s) s := by
  have j := radius_diff p s
  have q := radius_pos p s
  have y : HasDerivAt A.X (-A.second (radius t s)) (radius t s) := A.dx _ q
  convert (y.comp s j).neg.mul ((hasDerivAt_id' s).div j q.ne') using 1 <;> try rfl
  simp only [curvature,Function.comp_apply,Pi.neg_apply,Pi.div_apply]
  field_simp
  linear_combination A.X (radius t s) * radius_sq t s

def mass (t s : ℝ) := s^5*A.field t s
def flux (t s : ℝ) := s^3*(5*A.field t s + s*A.first t s)
def response (t s : ℝ) :=
  A.field t s + 3/5*s*A.first t s + s^2/15*A.curvature t s

theorem mass_diff (p : 0 < t) (s : ℝ) :
    HasDerivAt (A.mass t) (s*A.flux t s) s := by
  convert ((hasDerivAt_id' s).pow 5).mul (A.field_diff p s) using 1 <;> try rfl
  norm_num [flux]
  ring

theorem flux_diff (p : 0 < t) (s : ℝ) :
    HasDerivAt (A.flux t) (15*s^2*A.response t s) s := by
  convert ((hasDerivAt_id' s).pow 3).mul (((A.field_diff p s).const_mul 5).add
    ((hasDerivAt_id' s).mul (A.first_diff p s))) using 1 <;> try rfl
  norm_num [response,Pi.add_apply,Pi.mul_apply]
  ring

def delta (f : ℝ → ℝ → ℝ) (t s : ℝ) := change (fun r => f r s) t

theorem delta_diff {f g : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (a : ∀ r, 0 < r → ∀ z, HasDerivAt (f r) (w z*g r z) z)
    (p : 0 < t) (s : ℝ) :
    HasDerivAt (delta f t) (w s*delta g t s) s := by
  convert ((a t p s).sub ((a (t+1) (by positivity) s).const_mul 2)).add
    (a (t+2) (by positivity) s) using 1 <;> try rfl
  unfold delta change
  ring

theorem descends {f g : ℝ → ℝ} {x y : ℝ} (p : x < y)
    (d : ∀ r, HasDerivAt f (g r) r) (b : f y < f x) :
    ∃ z ∈ Ioo x y, g z < 0 := by
  obtain ⟨z,u,v⟩ := exists_hasDerivAt_eq_slope f g p
    (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => d r)
  exact ⟨z,u,v.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr b) (sub_pos.mpr p))⟩

/-- Shift the response by a constant before testing for a drop. Its
first two weighted primitives are explicit polynomials. -/
theorem sign_of_mass_drop (p : 0 < t) {x y K : ℝ} (q : 0 < x) (a : x < y)
    (b : y^5*(delta A.field t y + K) < x^5*(delta A.field t x + K)) :
    ∃ z ∈ Ioo 0 y, delta A.response t z < -K := by
  let W := fun s => delta A.mass t s + s^5*K
  let U := fun s => delta A.flux t s + 5*s^3*K
  have m (s : ℝ) : W s = s^5*(delta A.field t s + K) := by
    unfold W delta change mass; ring
  have dW (s : ℝ) : HasDerivAt W (s*U s) s := by
    have e := delta_diff (w:=id) (g:=A.flux) (f:=A.mass) (fun _ => A.mass_diff) p s
    convert e.add (((hasDerivAt_id' s).pow 5).mul_const K) using 1 <;> try rfl
    norm_num [U]
    ring
  have dU (s : ℝ) : HasDerivAt U (15*s^2*(delta A.response t s + K)) s := by
    have e := delta_diff (w:=fun r => 15*r^2) (g:=A.response) (f:=A.flux)
      (fun _ => A.flux_diff) p s
    convert e.add ((((hasDerivAt_id' s).pow 3).const_mul 5).mul_const K) using 1 <;> try rfl
    norm_num
    ring
  rw [← m,← m] at b
  obtain ⟨z,d,k⟩ := descends a dW b
  have v := q.trans d.1
  have u : U z < U 0 := by
    rw [show U 0 = 0 by simp [U,delta,change,flux]]
    exact neg_of_mul_neg_right k v.le
  obtain ⟨r,h,j⟩ := descends v dU u
  exact ⟨r,⟨h.1,h.2.trans d.2⟩,by linarith only [neg_of_mul_neg_right j (by positivity)]⟩

/-- Two applications of the mean value theorem to the same time interval. -/
theorem field_delta (p : 0 < s) (t : ℝ) :
    ∃ r ∈ Ioo t (t+2), delta A.field t s = A.curvature s r := by
  let f := fun u => A.field s u - A.field s (u+1)
  let g := fun u => A.first s u - A.first s (u+1)
  have e (u : ℝ) : HasDerivAt f (g u) u := by
    simpa only [mul_one] using! (A.field_diff p u).sub
      ((A.field_diff p (u+1)).comp u ((hasDerivAt_id' u).add_const 1))
  obtain ⟨x,h,v⟩ := exists_hasDerivAt_eq_slope f g (lt_add_one t)
    (fun r _ => (e r).continuousAt.continuousWithinAt) (fun r _ => e r)
  obtain ⟨y,k,w⟩ := exists_hasDerivAt_eq_slope (A.first s) (A.curvature s) (lt_add_one x)
    (fun r _ => (A.first_diff p r).continuousAt.continuousWithinAt) (fun r _ => A.first_diff p r)
  refine ⟨y,⟨h.1.trans k.1,by linarith only [k.2,h.2]⟩,?_⟩
  simp only [add_sub_cancel_left,div_one,f,g,show t+1+1 = t+2 by ring] at v w
  have flip (a b : ℝ) : A.field a b = A.field b a := by rw [field,field,radius,radius,add_comm]
  simp only [delta,change]
  rw [flip t s,flip (t+1) s,flip (t+2) s]
  linarith only [v,w]

theorem curvature_upper (p : 0 < t) (s : ℝ) :
    A.curvature t s ≤ A.second (radius t s) := by
  have b := radius_pos p s
  have q := A.curvature_nonneg b
  rw [curvature,div_le_iff₀ (by positivity),radius_sq]
  linarith only [mul_nonneg q (sq_nonneg t),
    mul_nonneg (div_nonneg (A.down _ b) b.le) (sq_nonneg t)]

theorem curvature_lower (p : 0 < t) (a : t ≤ s) :
    3/7*A.second (radius t s) ≤ A.curvature t s := by
  have b := radius_pos p s
  have q := A.curvature_nonneg b
  have e : 7*(A.X (radius t s) / radius t s) ≤ A.second (radius t s) := by
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact le_add_of_nonneg_left (A.subharmonic _ b)
  rw [curvature,le_div_iff₀ (by positivity),radius_sq]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg t),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le a 2) q]

/-- The axial power bound on the centered reading also bounds its second
derivative. Both terms in the radial identity have the required decay. -/
theorem second_power (p : 0 < t) (a : t ≤ s) (h : A.Y s ≤ (t/s)^6*A.Y t) :
    A.second s ≤ (t/s)^6 * A.second t := by
  have q := p.trans_le a
  have b : A.L s ≤ (t/s)^6 * A.L t := by
    have u := A.ratio_anti p q a
    calc
      A.L s = A.ratio s * A.Y s := (div_mul_cancel₀ _ (A.pos _ q).ne').symm
      _ ≤ A.ratio t * ((t/s)^6*A.Y t) :=
        mul_le_mul u h (A.pos _ q).le (A.ratio_nonneg p)
      _ = _ := by rw [mul_left_comm,ratio,div_mul_cancel₀ _ (A.pos _ p).ne']
  have d : 7/s*A.X s ≤ (t/s)^6*(7/t*A.X t) := by
    have v := weighted A.dx A.subharmonic p q a
    have w : s^7*A.X s ≤ t^7*A.X t := v
    have y : s^7*A.X s ≤ s^2*(t^5*A.X t) :=
      w.trans (by rw [show t^7 = t^2*t^5 by ring,mul_assoc]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le a 2)
                    (mul_nonneg (by positivity) (A.down _ p)))
    field_simp
    apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
    linarith only [y]
  rw [second,second,mul_add]
  exact add_le_add b d

/-- A linear search distance suffices for every separation at least 20.
The constant 32 is chosen to leave room in the two moment comparisons. -/
theorem negative_linear (h : 20 ≤ t)
    (power : ∀ x y, 0 < x → x ≤ y → A.Y y ≤ (x/y)^6*A.Y x)
    (strict : ∀ x, 0 < x → 0 < A.second x) :
    ∃ s ∈ Ioo 0 (32*t), delta A.response t s < -(A.second (3/2*t)/536870912) := by
  have p : 0 < t := by linarith
  have q : 0 < 32*t := by positivity
  have d : 0 < 3/2*t := by positivity
  have k : 3/2*t ≤ 32*t := by linarith
  obtain ⟨x,a,b⟩ := A.field_delta p t
  obtain ⟨y,c,e⟩ := A.field_delta q t
  have f : radius t x ≤ 3/2*t := by
    apply (sq_le_sq₀ (radius_pos p x).le d.le).mp
    rw [radius_sq]
    have u : x ≤ 11/10*t := by linarith only [a.2,h]
    linarith only [pow_le_pow_left₀ (p.trans a.1).le u 2,sq_nonneg t]
  have g : 32*t ≤ radius (32*t) y := by
    apply (sq_le_sq₀ q.le (radius_pos q y).le).mp
    rw [radius_sq]
    exact le_add_of_nonneg_right (sq_nonneg y)
  have l : 3/7 * A.second (3/2*t) ≤ A.curvature t x :=
    (mul_le_mul_of_nonneg_left (A.second_falls (radius_pos p x) d f)
    (by norm_num : (0:ℝ) ≤ 3/7)).trans (A.curvature_lower p a.1.le)
  have r : A.curvature (32*t) y ≤ (3/2*t / (32*t))^6 * A.second (3/2*t) :=
    ((A.curvature_upper q y).trans (A.second_falls q (radius_pos q y) g)).trans
    (A.second_power d k (power _ _ d k))
  apply A.sign_of_mass_drop p p (by linarith : t < 32*t)
  rw [b,e]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left r _) (pow_nonneg q.le 5))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (add_le_add_left l _) (pow_nonneg p.le 5))
  rw [mul_div_mul_right _ _ p.ne']
  have j := mul_pos (pow_pos p 5) (strict _ d)
  linarith only [j]

end Data
end
end Theory.WilsonInvariant

namespace Theory.WilsonLaplace.Quartic
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes WilsonInvariant WilsonInvariant.Data Real

variable {t i : Index} {F : V → ℝ} {P : Index → V → ℝ} {b r : ℝ}
  (h : Balance t F P) (a : PositiveTime t F)
  (m : AntitoneOn (value t F) (Ioi 0)) (l : Tendsto (value t F) atTop (𝓝 b))
  (u : ∀ r, 0 < r → b < value t F r)

local notation "A" => system h a m l u

theorem radial_response (w : Covariant t F) (e : i ∈ side t)
    (p : 0 < r) (s : ℝ) :
    F (point t i r s) - b = (A).response r s := by
  have y : ‖point t i r s‖ = radius r s :=
    (sq_eq_sq₀ (norm_nonneg _) (radius_pos p s).le).mp
      ((point_norm e r s).trans (radius_sq r s).symm)
  have q := radius_pos p s
  have v : D t F (spine t (radius r s)) = -(A).X (radius r s) := (neg_neg _).symm
  have j : (A).second (radius r s) = D t (D t F) (spine t (radius r s)) :=
    second_system h a m l u q
  have f : value t F (radius r s) = (A).Y (radius r s) + b := (sub_add_cancel _ _).symm
  have k : point t i r s ∈ above t := across_above e p s
  rw [profile_eq w h k,y,point_space e,← j,v,f,response,field,first,curvature]
  rw [show r^2 = radius r s ^ 2 - s^2 by rw [radius_sq,add_sub_cancel_right]]
  field_simp
  ring

theorem negative_increment (w : Covariant t F) (e : i ∈ side t) (q : 20 ≤ r)
    (power : ∀ x y, 0 < x → x ≤ y → (A).Y y ≤ (x/y)^6*(A).Y x)
    (strict : ∀ x, 0 < x → 0 < (A).second x) :
    ∃ s ∈ Ioo 0 (32*r), increment t F (point t i r s) < -((A).second (3/2*r)/536870912) := by
  obtain ⟨s,p,v⟩ := (A).negative_linear q power strict
  have j (r : ℝ) (a' : 0 < r) := radial_response h a m l u w e a' s
  refine ⟨s,p,?_⟩
  rw [increment_point t i F _ _ b,j _ (by linarith),j _ (by linarith),j _ (by linarith)]
  exact v

end
end Theory.WilsonLaplace.Quartic
