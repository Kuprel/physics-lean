import FromAxioms.ConnectionJets
import FromAxioms.FluxPump

/-!
# The leading action of a convergent local expansion

Allow infinitely many words of unbounded dimension and derivative
order. The grading is by engineering dimension and derivative order
separately. The field counts describe words after integrations by
parts. We only require that a derivative have something to act on.

At a point of absolute convergence of the evaluated expansion, the
terms outside the five sectors obey a uniform estimate for both
rescalings between zero and one. The existence of such an expansion
is an input. No convergence of an arbitrary quantum field theory is
asserted.
-/
namespace FromAxioms.ActionSeries
open ActionBasis Charges ChargeTests LeadingAction
noncomputable section

def twice (w : Word) :=
  3*(w.left.length+w.right.length) + 2*(w.phi+w.dual+w.deriv) + 4*(w.strength+w.curvature)

def dim (w : Word) := twice w / 2

def derivatives (w : Word) := w.deriv + w.strength + 2*w.curvature

def low (w : Word) := dim w ≤ 4 ∧ derivatives w ≤ 2

def acts (w : Word) := 0 < w.deriv →
  0 < w.left.length + w.right.length + w.phi + w.dual + w.strength + w.curvature

theorem integer_dimension {w : Word} (hs : slots w) : twice w = 2 * dim w := by
  simp only [slots,Nat.even_iff] at hs
  unfold dim twice
  omega

/-- No neutral Lorentz scalar of these orders needs more derivatives
than the number of matter fields. The problematic remaining case
would be a single differentiated charged scalar. -/
theorem first_order {w : Word} {q r : ℝ} (ha : acts w) (hs : slots w)
    (hc : charge q r w = 0) (h : low w) : order w := by
  have hi := integer_dimension hs
  obtain ⟨hd,hj⟩ := h
  unfold derivatives at hj
  refine ⟨?_,hj,show twice w ≤ 8 by omega⟩
  by_contra! bad
  have hx := ha (by omega)
  simp only [slots,Nat.even_iff] at hs
  have hl : w.left = [] := List.length_eq_zero_iff.mp (by omega)
  have hr : w.right = [] := List.length_eq_zero_iff.mp (by omega)
  have he : w.phi = w.dual := by simpa [charge,hl,hr,sub_eq_zero] using hc
  omega

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (P : Word → M)

def symmetric (q r : ℝ) :=
  (∀ w, P w ≠ 0 → acts w ∧ ActionCovariance.balanced w ∧ ActionCovariance.strength w) ∧
    ∀ (θ : ℝ) w, ChiralMeasure.rotation (charge q r w) θ • P w = P w

variable {q r : ℝ}

theorem neutral (symm : symmetric P q r) {w : Word} (hw : P w ≠ 0) :
    charge q r w = 0 := by
  have h (θ : ℝ) : ChiralMeasure.rotation (charge q r w) θ = 1 := by
    apply smul_left_injective ℂ hw
    simpa only [one_smul] using symm.2 θ w
  by_contra hc
  have hh := h (Real.pi / charge q r w)
  rw [ChiralMeasure.rotation,Complex.ofReal_div,mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc),mul_comm,Complex.exp_pi_mul_I] at hh
  norm_num at hh

theorem selection (family_ok : Consistent (family q r)) (symm : symmetric P q r)
    {w : Word} (hw : P w ≠ 0) : low w ↔ w ∈ basis := by
  rw [← classification family_ok]
  constructor
  · intro h
    obtain ⟨ha,hb,hf⟩ := symm.1 w hw
    have hs := (ActionCovariance.balanced_iff w).mp hb
    have hc := neutral P symm hw
    exact ⟨first_order ha hs hc h,hs,(ActionCovariance.strength_iff w).mp hf,hc⟩
  · intro h
    exact ⟨show twice w / 2 ≤ 4 from Nat.div_le_of_le_mul
      (show twice w ≤ 4 * 2 from h.1.2.2),h.1.2.1⟩

def weight (t s : ℝ) (w : Word) := t ^ dim w * s ^ derivatives w

def scaled (t s : ℝ) (eval : Word → M → ℂ) (w : Word) (m : M) :=
  weight t s w • eval w m

def retained : Word →₀ M :=
  Finsupp.onFinset basis (fun w => if w ∈ basis then P w else 0)
    (fun w h => by by_contra hn; simp [hn] at h)

omit [Module ℂ M] in
theorem coefficient (w : Word) (hw : w ∈ basis) : retained P w = P w := by
  simp [retained,hw]

def five (A : Word →₀ M) (e : Word → M → ℂ) :=
  sector A e gravity + sector A e ActionBasis.gauge + sector A e matter +
    (sector A e scalar + sector A e potential) + (masses A e + star (masses A e))

theorem decomposition (family_ok : Consistent (family q r)) (t s : ℝ)
    (eval : Word → M → ℂ) (zero : ∀ w, eval w 0 = 0)
    (real : ∀ w ∈ yukawa, eval (bar w) (P (bar w)) = star (eval w (P w))) :
    (∑ w ∈ basis, scaled t s eval w (P w)) = five (retained P) (scaled t s eval) := by
  have sup : (retained P).support ⊆ basis := Finsupp.support_onFinset_subset
  have h := (support family_ok (retained P)).mpr sup
  have hz (w : Word) : scaled t s eval w 0 = 0 := by simp [scaled,zero]
  have hr (w : Word) (hw : w ∈ yukawa) :
      scaled t s eval (bar w) (retained P (bar w)) =
        star (scaled t s eval w (retained P w)) := by
    have h₁ : w ∈ basis := by simp [basis,hw]
    have h₂ : bar w ∈ basis := Finset.mem_union_right _ (Finset.mem_image_of_mem bar hw)
    have he : weight t s (bar w) = weight t s w := by
      simp only [weight,dim,twice,derivatives,bar,add_comm w.right.length w.left.length,
        add_comm w.dual w.phi]
    rw [coefficient P w h₁,coefficient P _ h₂,scaled,scaled,he,real w hw,star_smul,
      star_trivial (weight t s w)]
  have hd := decompose (retained P) (scaled t s eval) family_ok h hz hr
  rw [three,Finsupp.sum_of_support_subset _ sup _ (fun w _ => hz w)] at hd
  refine Eq.trans (Finset.sum_congr rfl ?_) hd
  intro w hw
  rw [coefficient P w hw]

theorem small {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (w : Word) (h : ¬low w) : weight t s w ≤ t^5 + s^3 := by
  obtain ⟨ht₀,ht₁⟩ := ht
  obtain ⟨hs₀,hs₁⟩ := hs
  unfold weight
  by_cases hd : dim w ≤ 4
  · have hd' : 3 ≤ derivatives w := by unfold low at h; omega
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht₀ ht₁)).trans
      ((pow_le_pow_of_le_one hs₀ hs₁ hd').trans (le_add_of_nonneg_left (by positivity)))
  · exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs₀ hs₁)).trans
      ((pow_le_pow_of_le_one ht₀ ht₁ (show 5 ≤ dim w by omega)).trans
        (le_add_of_nonneg_right (by positivity)))

/-- A quantitative error estimate valid uniformly up to unit scale. -/
theorem tailBound (family_ok : Consistent (family q r)) (symm : symmetric P q r)
    (eval : Word → M → ℂ) (zero : ∀ w, eval w 0 = 0)
    (abs : Summable fun w => ‖eval w (P w)‖)
    {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖(∑' w, scaled t s eval w (P w)) - ∑ w ∈ basis, scaled t s eval w (P w)‖ ≤
      (t^5 + s^3) * ∑' w, ‖eval w (P w)‖ := by
  let f := fun w => scaled t s eval w (P w)
  let g := fun w => ‖eval w (P w)‖
  have ht₀ := ht.1
  have hs₀ := hs.1
  have he (w : Word) : ‖f w‖ = weight t s w * g w := by
    simp only [f,scaled,norm_smul,g,Real.norm_of_nonneg
      (show 0 ≤ weight t s w by unfold weight; positivity)]
  have hf : Summable f := by
    apply Summable.of_norm_bounded abs
    intro w
    rw [he]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ (pow_le_one₀ ht.1 ht.2) (by positivity) (pow_le_one₀ hs.1 hs.2))
  let S := (↑basis : Set Word)ᶜ
  have hg : Summable g := abs
  have hb (w : S) : ‖f w.val‖ ≤ (t^5+s^3) * g w.val := by
    rw [he]
    by_cases h : P w.val = 0
    · simp [g,h,zero]
    · exact mul_le_mul_of_nonneg_right
        (small ht hs _ (fun hl => w.property ((selection P family_ok symm h).mp hl)))
        (norm_nonneg _)
  have hs' := hf.sum_add_tsum_compl (s := basis)
  change ‖(∑' w, f w) - ∑ w ∈ basis, f w‖ ≤ (t^5+s^3) * ∑' w, g w
  rw [← hs',add_sub_cancel_left]
  have hx : Summable (fun w : S => ‖f w.val‖) := (hf.subtype S).norm
  calc
    _ ≤ ∑' w : S, ‖f w.val‖ := norm_tsum_le_tsum_norm hx
    _ ≤ ∑' w : S, (t^5+s^3) * g w.val :=
      hx.tsum_le_tsum hb ((hg.subtype S).mul_left _)
    _ = (t^5+s^3) * ∑' w : S, g w.val := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hg.tsum_subtype_le g S (fun w => norm_nonneg _)) (by positivity)

/-- MapID leading-gravity-matter-action. The two probes force the
charges. The two separate gradings select exactly the supported
leading terms. Evaluate them, combining the conjugate mass vertices. -/
theorem leading_gravity_matter_action {n : ℕ} (hn : 0 < n)
    (h₀ : FluxPump.admits (copies n (family q r)) 0 0)
    (h₁ : FluxPump.admits (copies n (family q r)) 0 1)
    (symm : symmetric P q r) (eval : Word → M → ℂ)
    (zero : ∀ w, eval w 0 = 0)
    (real : ∀ w ∈ yukawa, eval (bar w) (P (bar w)) = star (eval w (P w)))
    (abs : Summable fun w => ‖eval w (P w)‖) :
    (∀ w, P w ≠ 0 → (low w ↔ w ∈ basis)) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖(∑' w, scaled t s eval w (P w)) - five (retained P) (scaled t s eval)‖ ≤
        (t^5 + s^3) * ∑' w, ‖eval w (P w)‖ := by
  have ok := FluxPump.gauge_anomaly_cancellation hn h₀ h₁
  refine ⟨fun _ hw => selection P ok symm hw,fun t ht s hs => ?_⟩
  rw [← decomposition P ok t s eval zero real]
  exact tailBound P ok symm eval zero abs ht hs

section Application
open ConnectionJets
variable {I R V : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module R V]
    (L : Submodule ℂ R)

/-- A gauge invariant density need only be expanded in a frame with
A = 0 and antisymmetric first derivatives. The same bound then applies
in every gauge. The evaluation can also carry fixed gravitational jets. -/
theorem in_every_gauge {n : ℕ} (hn : 0 < n)
    (h₀ : FluxPump.admits (copies n (family q r)) 0 0)
    (h₁ : FluxPump.admits (copies n (family q r)) 0 1)
    (symm : symmetric P q r) (bracket : closed L)
    (density : ℝ → ℝ → Raw I R V → ℂ) (inv : ∀ t s, gaugeInvariant L (density t s))
    (e : Covariant I R V → Word → M → ℂ)
    (zero : ∀ x w, e x w 0 = 0)
    (real : ∀ x, ∀ w ∈ yukawa, e x (bar w) (P (bar w)) = star (e x w (P w)))
    (abs : ∀ x, Summable fun w => ‖e x w (P w)‖)
    (expand : ∀ x : Covariant I R V, (∀ i k, x.F i k ∈ L) → (∀ i k, x.F i k = -x.F k i) →
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
        density t s (sectionAt x) = ∑' w, scaled t s (e x) w (P w))
    (j : Raw I R V) (hj : legal L j)
    {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖density t s j - five (retained P) (scaled t s (e (reduce j)))‖ ≤
      (t^5 + s^3) * ∑' w, ‖e (reduce j) w (P w)‖ := by
  have values (i k : I) : (reduce j).F i k ∈ L :=
    L.add_mem (L.sub_mem (hj.2 i k) (hj.2 k i)) (bracket _ (hj.1 i) _ (hj.1 k))
  have skew (i k : I) : (reduce j).F i k = -(reduce j).F k i := by
    simp only [reduce]
    abel
  obtain ⟨g,hg⟩ := (factor L _ bracket).mp (inv t s)
  obtain ⟨ok,eq⟩ := all_curvatures L (reduce j) values skew
  have same : density t s j = density t s (sectionAt (reduce j)) := by
    rw [hg _ hj,hg _ ok,eq]
  rw [same,expand _ values skew t ht s hs]
  exact (leading_gravity_matter_action P hn h₀ h₁ symm _ (zero _) (real _) (abs _)).2 t ht s hs

end Application
end
end FromAxioms.ActionSeries
