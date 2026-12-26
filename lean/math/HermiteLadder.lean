import math.GaussianSchwartz

/-!
# Raising and lowering operators on the line
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

abbrev S := 𝓢(ℝ,ℂ)
abbrev X : S →L[ℂ] S := position (1 : ℝ)
abbrev D : S →L[ℂ] S := derivCLM ℂ ℂ
abbrev j : S →L[ℂ] H := toLpCLM ℂ ℂ 2 volume

@[simp] theorem coord (f : S) (x : ℝ) : X f x = (x:ℂ) * f x := by
  simp [X,position_apply,symbol]

theorem gradient (s : ℝ) (f : S) : momentum s (1:ℝ) f = (-I * s) • D f := rfl

theorem commutator (f : S) : D (X f) = f + X (D f) := by
  ext x : 1
  rw [add_apply,coord,D,derivCLM_apply,derivCLM_apply]
  rw [show ⇑(X f) = fun t : ℝ => (t:ℂ) * f t from funext (coord f)]
  simpa using! (((hasDerivAt_id' x).ofReal_comp).mul (f.hasDerivAt x)).deriv

theorem coord_pair (f g : S) : ⟪j (X f),j g⟫_ℂ = ⟪j f,j (X g)⟫_ℂ :=
  graph_pair _ (position_test _ _) (position_test _ _)

theorem deriv_pair (f g : S) : ⟪j (D f),j g⟫_ℂ = -⟪j f,j (D g)⟫_ℂ := by
  have e := (derivative_graph (one_ne_zero : (1:ℝ) ≠ 0) 1 (j g) (j (D g))).mp
  apply e _ f
  simpa only [gradient,wave_smul] using! momentum_test 1 1 g

def raise (a : ℝ) : S →L[ℂ] S := (a:ℂ) • X - D
def lower (a : ℝ) : S →L[ℂ] S := (a:ℂ) • X + D

theorem raise_eq (a : ℝ) (f : S) : raise a f = (a:ℂ) • X f - D f := rfl
theorem lower_eq (a : ℝ) (f : S) : lower a f = (a:ℂ) • X f + D f := rfl

theorem adjoint (a : ℝ) (f g : S) :
    ⟪j (raise a f),j g⟫_ℂ = ⟪j f,j (lower a g)⟫_ℂ := by
  rw [raise_eq,lower_eq,map_sub,map_add,map_smul,map_smul,inner_sub_left,inner_add_right,
    inner_smul_left,inner_smul_right,conj_ofReal,coord_pair,deriv_pair,sub_neg_eq_add]

theorem adjoint' (a : ℝ) (f g : S) :
    ⟪j (lower a f),j g⟫_ℂ = ⟪j f,j (raise a g)⟫_ℂ := by
  rw [← inner_conj_symm,← adjoint,inner_conj_symm]

theorem ladder_comm (a : ℝ) (f : S) :
    lower a (raise a f) = raise a (lower a f) + (2*(a:ℂ)) • f := by
  simp only [raise_eq,lower_eq,map_add,map_sub,map_smul,commutator]
  module

theorem factorization (a : ℝ) (f : S) :
    raise a (lower a f) + (a:ℂ) • f = (a:ℂ)^2 • X (X f) - D (D f) := by
  simp only [raise_eq,lower_eq,map_add,map_smul,commutator]
  module


theorem j_injective : Function.Injective j := by
  intro f g e
  apply DFunLike.coe_injective
  apply (f.continuous.ae_eq_iff_eq volume g.continuous).mp
  have ef : ⇑(j f) =ᵐ[volume] ⇑f := f.coeFn_toLp two_ne_zero _
  exact (e ▸ ef.symm : ⇑f =ᵐ[volume] ⇑(j g)).trans (g.coeFn_toLp two_ne_zero _)

variable {a : ℝ} (ha : 0 < a)

/-- Hermite functions before normalization. -/
def hermite : ℕ → S
  | 0 => schwartz (-(a:ℂ)) 0 1 (by simp [ha])
  | n+1 => raise a (hermite n)

theorem vacuum (x : ℝ) : hermite ha 0 x = exp (-(a:ℂ) / 2 * (x:ℂ)^2) := by
  change packet (-(a:ℂ)) 0 1 x = _
  simp [packet,polynomial]

theorem low_zero : lower a (hermite ha 0) = 0 := by
  ext x : 1
  rw [lower_eq,add_apply,smul_apply,coord,D,derivCLM_apply,zero_apply,smul_eq_mul]
  change a * ((x:ℂ) * packet (-(a:ℂ)) 0 1 x) + deriv (packet (-(a:ℂ)) 0 1) x = 0
  rw [packet_deriv]
  ring

theorem step (n : ℕ) : raise a (hermite ha n) = hermite ha (n+1) := by rw [hermite]

theorem number (n : ℕ) :
    raise a (lower a (hermite ha n)) = (2 * (a:ℂ) * n) • hermite ha n := by
  induction n with
  | zero => simp [low_zero]
  | succ n ih =>
    rw [← step,ladder_comm,ih,map_add,map_smul,map_smul,Nat.cast_succ]
    module

theorem low_succ (n : ℕ) : lower a (hermite ha (n+1)) =
    (2 * (a:ℂ) * ((n:ℂ)+1)) • hermite ha n := by
  rw [← step,ladder_comm,number]
  module

abbrev vector (n : ℕ) := j (hermite ha n)

theorem nonzero (n : ℕ) : vector ha n ≠ 0 := by
  intro h
  have he := j_injective (h.trans (map_zero j).symm)
  clear h
  induction n with
  | zero =>
    have h := DFunLike.congr_fun he (0:ℝ)
    rw [vacuum,zero_apply] at h
    exact exp_ne_zero _ h
  | succ n ih =>
    have h := low_succ ha n
    rw [he,map_zero] at h
    exact ih ((smul_eq_zero.mp h.symm).resolve_left (by
      exact_mod_cast (show 2*a*((n:ℝ)+1) ≠ 0 by positivity)))



theorem orthogonal {m n : ℕ} (hmn : m ≠ n) :
    ⟪vector ha m, vector ha n⟫_ℂ = 0 := by
  have h := adjoint a (lower a (hermite ha m)) (hermite ha n)
  rw [adjoint',number,number,map_smul,map_smul,inner_smul_left,inner_smul_right,
    map_mul,map_mul,conj_ofReal,map_ofNat,map_natCast] at h
  have he : (2*(a:ℂ)*m - 2*(a:ℂ)*n) * ⟪vector ha m, vector ha n⟫_ℂ = 0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr h
  rw [← mul_sub] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by exact_mod_cast
    (show 2*a ≠ 0 by positivity)) (sub_ne_zero.mpr (by exact_mod_cast hmn)))

theorem coordinate_sum (f : S) :
    raise a f + lower a f = (2 * (a:ℂ)) • X f := by
  rw [raise_eq,lower_eq]
  module

/-- Differential realization, with arbitrary positive scale s. -/
def differential (s m w : ℝ) (f : S) :=
  (-(s:ℂ)^2 / (2*m)) • D (D f) + ((m:ℂ)*w^2/2) • X (X f)

def energy (s w : ℝ) (n : ℕ) : ℝ := s*w*(n+1/2)

theorem eigenfunction {s m w : ℝ} (hs : 0 < s) (hm : 0 < m) (hw : 0 < w) (n : ℕ) :
    let h : 0 < m * w / s := by positivity
    differential s m w (hermite h n) = (energy s w n:ℂ) • hermite h n := by
  intro h
  have e := factorization (m*w/s) (hermite h n)
  rw [number] at e
  have hs' := ofReal_ne_zero.mpr hs.ne'
  have hm' := ofReal_ne_zero.mpr hm.ne'
  rw [differential,energy]
  have e' := congrArg (fun x : S => ((s:ℂ)^2/(2*m)) • x) e
  push_cast at e' ⊢
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -e'



end
end Theory.Oscillator
