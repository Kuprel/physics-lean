import math.DropletJetIntegral

/-!
# Interior multipoles of the scalar droplet field

The reading uses the profile and horizontal derivatives only. The
integral representation proves what these operations measure. The
height is positive throughout.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory Complex

def spin (u : Profile ℂ) : ℕ → Profile ℂ
  | 0 => fun a b y => (Real.pi:ℂ)*u a b y
  | k+1 => fun a b y =>
    (dx (spin u k) a b y + I * db (spin u k) a b y) / (2*((k:ℂ)+2))

def reading (u : Profile ℂ) (k : ℕ) (y : ℝ) :=
  ((y:ℂ)^2)^(k+1) * spin u k 0 0 y

variable {f : ℂ → ℂ} {y : ℝ}

theorem layer_zero (f : ℂ → ℂ) (a b y : ℝ) :
    (Real.pi:ℂ) * surface f a b y = layer 0 f a b y := by
  have p : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [surface_eq,integrate,Complex.real_smul,ofReal_inv,← mul_assoc,mul_inv_cancel₀ p,one_mul]
  simp only [layer,values,jet,pow_zero,mul_one,entry,Complex.real_smul]

theorem layer_step (hf : Integrable f) (k : ℕ) (a b : ℝ) (hy : 0 < y) :
    (dx (layer k f) a b y + I*db (layer k f) a b y) / (2*((k:ℂ)+2)) =
      layer (k+1) f a b y := by
  obtain ⟨p,l⟩ := layer_x hf k a b hy
  obtain ⟨q,r⟩ := layer_b hf k a b hy
  have u : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : k+2 ≠ 0)
  rw [dx,db,l.deriv,r.deriv,div_eq_iff (mul_ne_zero (by norm_num) u),
    ← integral_const_mul,← integral_add p (q.const_mul I),layer,← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [horizontal,lateral,values]
  rw [← mul_assoc,← add_mul,combine]
  ring

theorem formula (hf : Integrable f) (k : ℕ) (a b : ℝ) (hy : 0 < y) :
    spin (surface f) k a b y = layer k f a b y := by
  induction k generalizing a b with
  | zero => exact layer_zero _ _ _ _
  | succ k ih =>
    simp only [spin,dx,db,ih]
    exact layer_step hf k a b hy

theorem regular (hf : Integrable f) (k : ℕ) (a b : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ (fun x => spin (surface f) k x b y) a ∧
    DifferentiableAt ℝ (fun t => spin (surface f) k a t y) b := by
  simp only [formula hf k _ _ hy]
  exact ⟨(layer_x hf k a b hy).2.differentiableAt,(layer_b hf k a b hy).2.differentiableAt⟩

end
end Theory.Droplet.Multipole
