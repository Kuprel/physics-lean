import FromAxioms.RadialGrowth

/-!
# The bound energies of the regular Coulomb channels

Write the wave as a homogeneous harmonic polynomial of degree ℓ times
a radial factor u(r). Its squared radial norm has weight r^(2ℓ+2).
The factor u is smooth up to the origin. Only negative energies are
considered here. No polynomial form is required of a candidate state.
-/
namespace FromAxioms.HydrogenRadial
open Real Set Filter MeasureTheory Polynomial RadialGrowth
open scoped ContDiff Topology
noncomputable section

def channel (m γ : ℝ) (l : ℕ) (u : ℝ → ℝ) (r : ℝ) :=
  -(deriv (deriv u) r + 2*(l+1 : ℝ)/r * deriv u r) / (2*m) - γ/r * u r

def Normalizable (l : ℕ) (u : ℝ → ℝ) :=
  IntegrableOn (fun r => r^(2*l+2) * (u r)^2) (Ioi 0)

structure State (m γ E : ℝ) (l : ℕ) (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  finite : Normalizable l u
  nonzero : ∃ r : ℝ, 0 < r ∧ u r ≠ 0
  eigen : ∀ r : ℝ, 0 < r → channel m γ l u r = E * u r

def energy (m γ : ℝ) (n : ℕ) := -m * γ^2 / (2 * (n : ℝ)^2)

def damp (κ : ℝ) (f : ℝ → ℝ) (r : ℝ) := exp (-(κ*r)) * f r

variable {m γ E κ : ℝ} {l : ℕ} {u f : ℝ → ℝ}

theorem damp_smooth (κ : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (damp κ f) := by
  unfold damp; fun_prop

theorem damp_deriv (κ : ℝ) (hf : ContDiff ℝ ∞ f) :
    deriv (damp κ f) = damp κ (fun r => deriv f r - κ * f r) := by
  funext r
  have h := (((hasDerivAt_id' r).const_mul κ).neg.exp).mul (derivative hf r)
  exact (h.congr_deriv (show _ = exp (-(κ*r)) * (deriv f r - κ * f r) by
    simp only [Pi.neg_apply]; ring)).deriv

theorem damp_second (κ : ℝ) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (deriv (damp κ f)) r =
      exp (-(κ*r)) * (deriv (deriv f) r - 2*κ * deriv f r + κ^2 * f r) := by
  have hs := smooth_deriv hf
  have hh : ContDiff ℝ ∞ (fun r => deriv f r - κ * f r) := by fun_prop
  rw [damp_deriv κ hf,damp_deriv κ hh,damp]
  have he := (derivative hs r).sub ((derivative hf r).const_mul κ)
  erw [he.deriv]
  ring

theorem reduce (hm : 0 < m) (γ κ : ℝ) (l : ℕ) (hf : ContDiff ℝ ∞ f) :
    (∀ r : ℝ, 0 < r → channel m γ l (damp κ f) r = -(κ^2)/(2*m) * damp κ f r) ↔
      Equation κ (2*(κ*(l+1:ℝ)-m*γ)) (2*l+1) f := by
  unfold Equation
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  rw [channel,damp_second κ hf,damp_deriv κ hf]
  simp only [damp,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  have hpos := exp_pos (-(κ*r))
  constructor
  · intro h
    field_simp at h
    linear_combination -h
  · intro h
    field_simp
    linear_combination -h

theorem small_of_norm (h : Normalizable l (damp κ f)) : Small κ f := by
  intro A ε he
  by_contra! hn
  let s := Ioi (max A 1)
  have hi : IntegrableOn (fun _ : ℝ => ε^2) s := by
    have hsub : s ⊆ Ioi 0 := Ioi_subset_Ioi (le_max_of_le_right zero_le_one)
    apply (h.mono_set hsub).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := max A 1))] with r hr
    have h1 : 1 < r := (le_max_right _ _).trans_lt hr
    have hr' : ε ≤ |damp κ f r| := by
      rw [damp,abs_mul,abs_of_pos (exp_pos _),exp_neg,inv_mul_eq_div,
        le_div_iff₀ (exp_pos _)]
      exact hn r ((le_max_left _ _).trans_lt hr)
    rw [Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos he)]
    calc
      ε^2 ≤ |damp κ f r|^2 := pow_le_pow_left₀ he.le hr' _
      _ = (damp κ f r)^2 := sq_abs _
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1.le)
  simp [s,he.ne'] at hi

theorem necessary (hm : 0 < m) (hE : E < 0) (h : State m γ E l u) :
    ∃ j : ℕ, E = energy m γ (l+j+1) := by
  let k := sqrt (-(2*m*E))
  have hk : 0 < k := sqrt_pos.mpr (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hE))
  have hE' : E = -(k^2)/(2*m) := by
    unfold k
    rw [sq_sqrt (by rw [neg_nonneg]; exact (mul_neg_of_pos_of_neg (by positivity) hE).le)]
    field_simp
  let F := damp (-k) u
  have hf := damp_smooth (-k) h.smooth
  have he : damp k F = u := by
    funext r
    simp only [F,damp,← mul_assoc,← exp_add,neg_mul,neg_neg,neg_add_cancel,exp_zero,one_mul]
  have hEq : Equation k (2*(k*(l+1:ℝ)-m*γ)) (2*l+1) F :=
    (reduce hm γ k l hf).mp (by rw [he,← hE']; exact h.eigen)
  have hsm := small_of_norm (l := l) (κ := k) (f := F) (by rw [he]; exact h.finite)
  obtain ⟨r,hr,hr'⟩ := h.nonzero
  have hn : F r ≠ 0 := mul_ne_zero (exp_pos _).ne' hr'
  obtain ⟨j,hj⟩ := terminate hk hf hEq hsm ⟨r,hr,hn⟩
  refine ⟨j,?_⟩
  have key : k * ((l:ℝ)+j+1) = m*γ := by linarith
  rw [hE',energy]
  push_cast
  field_simp
  linear_combination -(k * ((l:ℝ)+j+1) + m*γ) * key

theorem poly_smooth (P : ℝ[X]) : ContDiff ℝ ∞ fun r => P.eval r := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial n a => simpa using (contDiff_const (c := a)).mul (contDiff_id.pow n)

/-- Starting at the constant solution, lift a solution of the shifted
equation one step. Its derivative is a scalar multiple of the old one. -/
theorem polynomial_solution (κ : ℝ) (j b : ℕ) :
    ∃ P : ℝ[X], P.eval 0 ≠ 0 ∧ Equation κ (-2*κ*j) b (fun r => P.eval r) := by
  induction j generalizing b with
  | zero =>
    refine ⟨1,by simp,?_⟩
    simp [Equation]
  | succ j ih =>
    obtain ⟨Q,h0,hq⟩ := ih (b+1)
    let P := X * Q.derivative + (C ((b:ℝ)+1) - C (2*κ)*X) * Q
    let g := fun r => Q.eval r
    let F := fun r => P.eval r
    let a := -2*κ*((j:ℝ)+1)
    have hF : F = fun r => r * deriv g r + ((b:ℝ)+1-2*κ*r) * g r := by
      funext r
      simp [F,P,g,Polynomial.deriv]
    have h1 (r) (hr : 0 < r) : deriv F r = a * g r := by
      have hs : ContDiff ℝ ∞ g := poly_smooth Q
      have hg := ((hasDerivAt_id' r).mul (RadialGrowth.derivative (smooth_deriv hs) r)).add
        ((((hasDerivAt_id' r).const_mul (2*κ)).const_sub ((b:ℝ)+1)).mul
          (RadialGrowth.derivative hs r))
      have he := hq r hr
      change r * deriv (deriv g) r + _ * deriv g r = _ * g r at he
      push_cast at he
      rw [hF]
      apply HasDerivAt.deriv
      apply hg.congr_deriv
      unfold a
      linear_combination he
    refine ⟨P,?_,?_⟩
    · change F 0 ≠ 0
      rw [hF]
      simpa [g] using mul_ne_zero (by positivity : (b:ℝ)+1 ≠ 0) h0
    · intro r hr
      have he : deriv F =ᶠ[𝓝 r] fun x => a * g x :=
        (eventually_gt_nhds hr).mono fun x hx => h1 _ hx
      change r * deriv (deriv F) r + _ * deriv F r = _ * F r
      rw [he.deriv_eq,deriv_const_mul_field,h1 r hr,hF]
      push_cast
      unfold a
      ring

theorem poly_integrable {a : ℝ} (ha : 0 < a) (P : ℝ[X]) :
    IntegrableOn (fun r => P.eval r * exp (-a*r)) (Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa [add_mul,Pi.add_def] using! hP.add hQ
  | monomial n c =>
    have h : IntegrableOn (fun r : ℝ => r^n * exp (-a*r)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1:ℝ) < n) one_pos ha
    simpa [mul_assoc,IntegrableOn] using! h.const_mul c

theorem poly_norm (hκ : 0 < κ) (l : ℕ) (P : ℝ[X]) :
    Normalizable l (damp κ (fun r => P.eval r)) := by
  have he := poly_integrable (mul_pos two_pos hκ) (X^(2*l+2) * P^2)
  have eq : (fun r => r^(2*l+2) * (damp κ (fun x => P.eval x) r)^2) =
      fun r => (X^(2*l+2)*P^2).eval r * exp (-(2*κ)*r) := by
    funext r
    simp only [damp,eval_mul,eval_pow,eval_X,mul_pow]
    rw [sq (exp _),← exp_add,show -(κ*r) + -(κ*r) = -(2*κ)*r by ring]
    ring
  rw [Normalizable,eq]
  exact he

theorem sufficient (hm : 0 < m) (hγ : 0 < γ) (l j : ℕ) :
    ∃ u, State m γ (energy m γ (l+j+1)) l u := by
  let k := m*γ / ((l:ℝ)+j+1)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨P,hP,he⟩ := polynomial_solution k j (2*l+1)
  let f := fun r => P.eval r
  have hf := poly_smooth P
  have hs := damp_smooth k hf
  refine ⟨damp k f,hs,poly_norm hk _ _,?_,?_⟩
  · have h0 : damp k f 0 ≠ 0 := mul_ne_zero (exp_pos _).ne' hP
    have hn := hs.continuous.continuousAt.eventually_ne h0
    have hn' : ∀ᶠ r in 𝓝[>] (0:ℝ), damp k f r ≠ 0 := hn.filter_mono nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and hn').exists
  · have hE : energy m γ (l+j+1) = -(k^2)/(2*m) := by
      unfold energy k; push_cast; field_simp
    rw [hE]
    apply (reduce hm γ k l hf).mpr
    rw [show 2 * (k * ((l:ℝ)+1) - m*γ) = -2*k*j by unfold k; field_simp; ring]
    exact he

theorem energy_iff (hm : 0 < m) (hγ : 0 < γ) (hE : E < 0) (l : ℕ) :
    (∃ u, State m γ E l u) ↔ ∃ j : ℕ, E = energy m γ (l+j+1) := by
  constructor
  · rintro ⟨u,h⟩
    exact necessary hm hE h
  · rintro ⟨j,rfl⟩
    exact sufficient hm hγ l j

theorem energy_injective (hm : 0 < m) (hγ : 0 < γ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : energy m γ a = energy m γ b) : a = b := by
  unfold energy at h
  field_simp at h
  have ha' : 0 < (a : ℝ) := by positivity
  have hb' : 0 < (b : ℝ) := by positivity
  exact_mod_cast (show (a : ℝ) = b by nlinarith)

theorem shell_iff (hm : 0 < m) (hγ : 0 < γ) {n : ℕ} (hn : 0 < n) (l : ℕ) :
    (∃ u, State m γ (energy m γ n) l u) ↔ l < n := by
  have he : energy m γ n < 0 := by
    unfold energy
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (by positivity))
      (by positivity)
  rw [energy_iff hm hγ he]
  constructor
  · rintro ⟨j,hj⟩
    have := energy_injective hm hγ hn (by omega) hj
    omega
  · intro h
    exact ⟨n-l-1,by rw [show l+(n-l-1)+1 = n by omega]⟩

theorem origin_nonzero (hm : 0 < m) (hE : E < 0) (h : State m γ E l u) : u 0 ≠ 0 := by
  intro h0
  let k := sqrt (-(2*m*E))
  have hk : 0 < k := sqrt_pos.mpr (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hE))
  have hE' : E = -(k^2)/(2*m) := by
    unfold k
    rw [sq_sqrt (by rw [neg_nonneg]; exact (mul_neg_of_pos_of_neg (by positivity) hE).le)]
    field_simp
  let F := damp (-k) u
  have hf := damp_smooth (-k) h.smooth
  have he : damp k F = u := by
    funext r
    simp only [F,damp,← mul_assoc,← exp_add,neg_mul,neg_neg,neg_add_cancel,exp_zero,one_mul]
  have hEq : Equation k (2*(k*(l+1:ℝ)-m*γ)) (2*l+1) F :=
    (reduce hm γ k l hf).mp (by rw [he,← hE']; exact h.eigen)
  have hsm := small_of_norm (l := l) (κ := k) (f := F) (by rw [he]; exact h.finite)
  obtain ⟨r,hr,hr'⟩ := h.nonzero
  exact (mul_ne_zero (exp_pos _).ne' hr' : F r ≠ 0)
    (zero_of_origin hk hf hEq hsm (by simp [damp,h0]) r hr)

/-- Each allowed angular channel has only one regular radial shape
up to the overall amplitude. -/
theorem proportional (hm : 0 < m) (hE : E < 0) {v : ℝ → ℝ}
    (hu : State m γ E l u) (hv : State m γ E l v) :
    ∃ c : ℝ, ∀ r : ℝ, 0 < r → u r = c * v r := by
  let c := u 0 / v 0
  let w := fun r => u r - c*v r
  have h0 : w 0 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (origin_nonzero hm hE hv)).symm
  refine ⟨c,?_⟩
  by_contra! hne
  have hw : State m γ E l w := by
    have h₁ := hu.smooth
    have h₂ := hv.smooth
    refine ⟨h₁.sub (contDiff_const.mul h₂),?_,?_,?_⟩
    · have hI := (hu.finite.const_mul 2).add (hv.finite.const_mul (2*c^2))
      refine hI.mono' (by unfold w; have := h₁.continuous; have := h₂.continuous; fun_prop) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with r hr
      change 0 < r at hr
      dsimp only [w,Pi.add_apply]
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ r^(2*l+2) by positivity) (sq_nonneg (u r + c*v r))]
    · obtain ⟨r,hr,he⟩ := hne
      exact ⟨r,hr,sub_ne_zero.mpr he⟩
    · intro r hr
      have dw {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
          deriv (fun x => p x - c*q x) = fun x => deriv p x - c*deriv q x := by
        funext x
        exact ((RadialGrowth.derivative hp x).sub
          ((RadialGrowth.derivative hq x).const_mul c)).deriv
      rw [channel,show deriv w = _ from dw h₁ h₂,dw (smooth_deriv h₁) (smooth_deriv h₂)]
      unfold w
      have hu' := hu.eigen r hr
      have hv' := hv.eigen r hr
      unfold channel at hu' hv'
      linear_combination hu' - c*hv'
  exact (origin_nonzero hm hE hw) h0

end
end FromAxioms.HydrogenRadial
