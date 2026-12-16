import FromAxioms.QuantumField

/-!
# Schwarzschild transmission

Use the tortoise coordinate x, growing toward infinity. The radial function
is r times the field coefficient. The incoming and outgoing coordinates
diagonalize the flux at every x, even where the potential is nonzero.
The boundary conditions are limits of these coordinates, so they control
both the field and its first derivative.
-/
namespace FromAxioms.RadialFlux
open Filter Topology Complex QuantumField
noncomputable section

def potential (G M : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  (1 - 2*G*M/r) * (l*(l+1)/r^2 + 2*G*M/r^3)

def incoming (ω : ℝ) (f p : ℝ → ℂ) (x : ℝ) :=
  phase (ω*x) * ((f x - p x/(I*ω))/2)

def outgoing (ω : ℝ) (f p : ℝ → ℂ) (x : ℝ) :=
  phase (-(ω*x)) * ((f x + p x/(I*ω))/2)

def W (f p : ℝ → ℂ) (x : ℝ) := f x * star (p x) - p x * star (f x)

variable {ω : ℝ} {f p : ℝ → ℂ}

theorem conserved {V : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (p x) x)
    (hp : ∀ x, HasDerivAt p (((V x - ω^2 : ℝ) : ℂ) * f x) x)
    (x y : ℝ) : W f p x = W f p y := by
  have d : ∀ t, HasDerivAt (W f p) 0 t := by
    intro t
    convert ((hf t).mul (hp t).star).sub ((hp t).mul (hf t).star) using 1 <;> try rfl
    simp
    ring
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) x y

def flux (ω : ℝ) (f p : ℝ → ℂ) (x : ℝ) :=
  ‖incoming ω f p x‖^2 - ‖outgoing ω f p x‖^2

theorem diagonal (hω : 0 < ω) (x : ℝ) :
    W f p x = 2 * I * ω * (flux ω f p x : ℂ) := by
  have hn : (ω:ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  simp only [W,flux,incoming,outgoing,norm_mul,norm_phase,one_mul,
    ofReal_sub,ofReal_pow,← mul_conj',star_def,map_div₀,map_sub,map_mul,
    map_add,conj_I,conj_ofReal,map_ofNat]
  field_simp
  ring

theorem balance {V : ℝ → ℝ} (hω : 0 < ω) (hf : ∀ x, HasDerivAt f (p x) x)
    (hp : ∀ x, HasDerivAt p (((V x - ω^2 : ℝ) : ℂ) * f x) x)
    {T R : ℂ} (hi : Tendsto (incoming ω f p) atTop (𝓝 1))
    (hr : Tendsto (outgoing ω f p) atTop (𝓝 R))
    (ht : Tendsto (incoming ω f p) atBot (𝓝 T))
    (ho : Tendsto (outgoing ω f p) atBot (𝓝 0)) :
    ‖T‖^2 = 1 - ‖R‖^2 ∧ ‖T‖^2 ∈ Set.Icc (0:ℝ) 1 := by
  have hc : flux ω f p = fun _ => flux ω f p 0 := by
    funext x
    have e := conserved hf hp x 0
    rw [diagonal hω, diagonal hω] at e
    exact ofReal_injective (mul_left_cancel₀ (by simp [I_ne_zero,hω.ne']) e)
  have top : Tendsto (flux ω f p) atTop (𝓝 (1 - ‖R‖^2)) := by
    simpa [flux] using! (hi.norm.pow 2).sub (hr.norm.pow 2)
  have bot : Tendsto (flux ω f p) atBot (𝓝 (‖T‖^2)) := by
    simpa [flux] using! (ht.norm.pow 2).sub (ho.norm.pow 2)
  rw [hc] at top bot
  have e := (tendsto_nhds_unique bot tendsto_const_nhds).trans
    (tendsto_nhds_unique top tendsto_const_nhds).symm
  exact ⟨e,sq_nonneg _,by linarith [sq_nonneg ‖R‖]⟩


/-- With unit incoming amplitude the incident current is proportional
to ω. The same factor multiplies the transmitted current and cancels. -/
theorem transmission {G M : ℝ} {l : ℕ} (r : ℝ → ℝ) (hω : 0 < ω)
    (hf : ∀ x, HasDerivAt f (p x) x)
    (hp : ∀ x, HasDerivAt p (((potential G M l (r x) - ω^2 : ℝ) : ℂ) * f x) x)
    {T R : ℂ} (hi : Tendsto (incoming ω f p) atTop (𝓝 1))
    (hr : Tendsto (outgoing ω f p) atTop (𝓝 R))
    (ht : Tendsto (incoming ω f p) atBot (𝓝 T))
    (ho : Tendsto (outgoing ω f p) atBot (𝓝 0)) :
    ω * ‖T‖^2 / ω = 1 - ‖R‖^2 ∧ ω * ‖T‖^2 / ω ∈ Set.Icc (0:ℝ) 1 := by
  rw [mul_div_cancel_left₀ _ hω.ne']
  exact balance (V := fun x => potential G M l (r x)) hω hf hp hi hr ht ho


end
end FromAxioms.RadialFlux
